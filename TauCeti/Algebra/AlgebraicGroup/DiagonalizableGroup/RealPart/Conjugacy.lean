/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.RealPart.Eigenvalue
public import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Semisimple
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Commuting
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Eigenvalue
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Naturality
import TauCeti.Algebra.Module.Torsion.Hom

/-!
# The real part of a conjugacy class in a disconnected group

Let `J` be an affine group over an algebraically closed field `k`, let `φ : N → J` be a homomorphism
from an affine group of finite type, and let `T = D(X)` be a maximal torus of `N`. The case to keep
in mind is an L-group `J = N ⋊ Γ`, with `N` the dual group and `Γ` a finite quotient of the Galois
group. Fix `ι : k → ℂ` and a real number `q`. This file attaches real cocharacters `ν : X → ℝ` of
`T` to a point `γ` of `J`, such as a representative of the Satake parameter of an unramified
representation.

The semisimple part `γ_ss` need not be conjugate to a point of `T`, because `J` may be disconnected.
But if a nonzero power of `γ` comes from `N`, then a nonzero power of `γ_ss` is conjugate under `N`
to a point of `T`. So some conjugate `φ(x) γ_ss φ(x)⁻¹` has a real part along `T`, in the sense of
`TauCeti.DiagonalizableGroup.HasRealPart`. We say that `ν` is a *real part of the conjugacy class*
of `γ` if it arises in this way (`TauCeti.DiagonalizableGroup.HasConjRealPart`).

If `φ` is a closed immersion and the class of `γ` has a real part, then its real parts form one
orbit of the Weyl group of `T` in `N`. If `F` is a point of `J` normalizing both `N` and `T`, such
as Frobenius, and `γ` lies in the coset `N F`, then this orbit is stable under the action of `F` on
the characters of `T`.

## Main definitions

* `TauCeti.DiagonalizableGroup.HasConjRealPart ι q f π γ ν`: `ν` is a real part of the conjugacy
  class of `γ` under `N`.

## Main results

* `TauCeti.DiagonalizableGroup.exists_hasConjRealPart`: a real part exists if a nonzero power of `γ`
  comes from `N`.
* `TauCeti.DiagonalizableGroup.HasConjRealPart.hasConjRealPart_iff_exists_mem_weylGroup`: the real
  parts, if there are any, form one orbit of the Weyl group.
* `TauCeti.DiagonalizableGroup.hasConjRealPart_conj_iff`: invariance under conjugation by `N`.
* `TauCeti.DiagonalizableGroup.hasConjRealPart_pow_pow_iff`: compatibility with replacing `(q, γ)`
  by `(q ^ d, γ ^ d)`.
* `TauCeti.DiagonalizableGroup.hasConjRealPart_mul_iff_of_pow_eq_one`: central factors of finite
  order do not change the real parts.
* `TauCeti.DiagonalizableGroup.HasConjRealPart.comp_normalizerCharacterHom`: stability under the
  action of Frobenius.
* `TauCeti.DiagonalizableGroup.HasConjRealPart.exists_iotaWeight_eq` and
  `TauCeti.DiagonalizableGroup.HasConjRealPart.forall_isIotaPure_zero_iff_eq_zero`: the weights of
  the eigenvalues of `γ` are values of `2 ν`, and if the weights of the torus on the representation
  generate the character group, then all of them are `0` exactly when `ν = 0`.
* `TauCeti.DiagonalizableGroup.HasConjRealPart.forall_exists_iotaWeight_eq_intCast_iff`: they are
  integers exactly when `2 ν` is integral at the weights of the torus on the representation.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §5, (5.1), and §6.
-/

public section

open WithConv BialgHom

namespace TauCeti.DiagonalizableGroup

open TauCeti.HopfAlgebra

universe u v

section Basic

variable {k H : Type u} {K X : Type*} [Field k] [PerfectField k] [CommRing H]
  [_root_.HopfAlgebra k H] [CommRing K] [_root_.HopfAlgebra k K] [CommGroup X]
  (ι : k →+* ℂ) (q : ℝ) (f : H →ₐc[k] K) (π : K →ₐc[k] MonoidAlgebra k X)

/-- Let `φ : N → J` be a homomorphism of affine groups with coordinate map `f`, and let
`D(X) → N` be a homomorphism with coordinate map `π`. The real cocharacter `ν` is a **real part of
the conjugacy class** of the point `γ` of `J` if it is a real part of a conjugate
`φ(x) γ_ss φ(x)⁻¹` of the semisimple part of `γ` by a point `x` of `N`. -/
def HasConjRealPart (γ : WithConv (H →ₐ[k] k)) (ν : Additive X →+ ℝ) : Prop :=
  ∃ x : WithConv (K →ₐ[k] k), HasRealPart ι q (π.comp f)
    (mapDomain f x * Point.semisimplePart k H k γ * (mapDomain f x)⁻¹) ν

theorem hasConjRealPart_iff {γ : WithConv (H →ₐ[k] k)} {ν : Additive X →+ ℝ} :
    HasConjRealPart ι q f π γ ν ↔ ∃ x : WithConv (K →ₐ[k] k), HasRealPart ι q (π.comp f)
      (mapDomain f x * Point.semisimplePart k H k γ * (mapDomain f x)⁻¹) ν :=
  Iff.rfl

variable {γ : WithConv (H →ₐ[k] k)} {ν : Additive X →+ ℝ}

/-- The conjugacy classes of `γ` and of its semisimple part have the same real parts. -/
@[simp]
theorem hasConjRealPart_semisimplePart_iff :
    HasConjRealPart ι q f π (Point.semisimplePart k H k γ) ν ↔ HasConjRealPart ι q f π γ ν := by
  rw [hasConjRealPart_iff, hasConjRealPart_iff,
    (isSemisimplePoint_iff_semisimplePart_eq_self (Point.semisimplePart k H k γ)).mp
      (isSemisimplePoint_semisimplePart γ)]

-- `simp↓`: apply before `BialgHom.mapDomain_apply` rewrites the conjugating point.
/-- **Invariance under conjugation.** Conjugating `γ` by a point of `N` does not change the real
parts of its conjugacy class. -/
@[simp↓]
theorem hasConjRealPart_conj_iff (y : WithConv (K →ₐ[k] k)) :
    HasConjRealPart ι q f π (mapDomain f y * γ * (mapDomain f y)⁻¹) ν ↔
      HasConjRealPart ι q f π γ ν := by
  rw [hasConjRealPart_iff, hasConjRealPart_iff, Point.semisimplePart_mul_mul_inv]
  refine (Equiv.mulRight y).exists_congr fun x ↦ ?_
  rw [Equiv.coe_mulRight, map_mul, mul_inv_rev]
  simp only [mul_assoc]

/-- Replacing `q` and `γ` by their `d`-th powers does not change the real parts of the conjugacy
class. This is the effect of passing to a place of residue degree `d`. -/
theorem hasConjRealPart_pow_pow_iff {d : ℕ} (hd : d ≠ 0) :
    HasConjRealPart ι (q ^ d) f π (γ ^ d) ν ↔ HasConjRealPart ι q f π γ ν := by
  simp only [hasConjRealPart_iff, Point.semisimplePart_pow, ← conj_pow,
    hasRealPart_pow_pow_iff ι q _ hd]

variable {ι q f π}

/-- A real part of the point `γ` itself is a real part of its conjugacy class. -/
theorem HasRealPart.hasConjRealPart (h : HasRealPart ι q (π.comp f) γ ν) :
    HasConjRealPart ι q f π γ ν := by
  obtain ⟨n, hn, t, ht, hν⟩ := (hasRealPart_iff ι q _).mp h
  refine ⟨1, (hasRealPart_iff ι q _).mpr ⟨n, hn, t, ?_, hν⟩⟩
  rw [map_one, one_mul, inv_one, mul_one, ← Point.semisimplePart_pow, ht]
  exact (isSemisimplePoint_iff_semisimplePart_eq_self _).mp ((isSemisimplePoint t).mapDomain _)

/-- Let `z` be a point of `J` of finite order commuting with `γ` and with the points of `N`. Then
every real part of the conjugacy class of `γ` is one of the class of `γ * z`. -/
theorem HasConjRealPart.mul_of_pow_eq_one (h : HasConjRealPart ι q f π γ ν)
    {z : WithConv (H →ₐ[k] k)} (hz : ∀ x : WithConv (K →ₐ[k] k), Commute (mapDomain f x) z)
    (hγz : Commute γ z) {m : ℕ} (hm : m ≠ 0) (hzm : z ^ m = 1) :
    HasConjRealPart ι q f π (γ * z) ν := by
  obtain ⟨x, hx⟩ := h
  -- The semisimple part of `z` has the same properties as `z`.
  have hc {g : WithConv (H →ₐ[k] k)} (hg : Commute g z) :
      Commute g (Point.semisimplePart k H k z) :=
    (Point.commute_semisimplePart_left_of_commute k H k hg.symm).symm
  have hs : Commute (Point.semisimplePart k H k γ) (Point.semisimplePart k H k z) :=
    hc (Point.commute_semisimplePart_left_of_commute k H k hγz)
  refine ⟨x, ?_⟩
  rw [Point.semisimplePart_mul_of_commute k H k hγz, ← mul_assoc, mul_assoc _ _ (mapDomain f x)⁻¹,
    ← (hc (hz x)).inv_left.eq, ← mul_assoc]
  refine hx.mul_of_pow_eq_one (((hc (hz x)).mul_left hs).mul_left (hc (hz x)).inv_left) hm ?_
  rw [← Point.semisimplePart_pow, hzm, Point.semisimplePart_one]

/-- **Central factors of finite order do not change the real parts.** Let `z` be a point of `J` of
finite order commuting with `γ` and with the points of `N`, such as a central point of finite order.
Then the conjugacy classes of `γ * z` and `γ` have the same real parts. -/
theorem hasConjRealPart_mul_iff_of_pow_eq_one {z : WithConv (H →ₐ[k] k)}
    (hz : ∀ x : WithConv (K →ₐ[k] k), Commute (mapDomain f x) z) (hγz : Commute γ z) {m : ℕ}
    (hm : m ≠ 0) (hzm : z ^ m = 1) :
    HasConjRealPart ι q f π (γ * z) ν ↔ HasConjRealPart ι q f π γ ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul_of_pow_eq_one hz hγz hm hzm⟩
  simpa using h.mul_of_pow_eq_one (z := z⁻¹) (fun x ↦ (hz x).inv_right)
    (hγz.mul_left (.refl z)).inv_right hm (by rw [inv_pow, hzm, inv_one])

/-- The Weyl group of the torus preserves the real parts of a conjugacy class. -/
theorem HasConjRealPart.comp_of_mem_weylGroup {hπ : Function.Surjective π}
    (h : HasConjRealPart ι q f π γ ν) {w : MulAut X} (hw : w ∈ weylGroup π hπ) :
    HasConjRealPart ι q f π γ (ν.comp w.toMonoidHom.toAdditive) := by
  obtain ⟨g, rfl⟩ := (mem_weylGroup_iff_exists_normalizerCharacterHom_eq π hπ).mp hw
  obtain ⟨x, hx⟩ := h
  refine ⟨(g : WithConv (K →ₐ[k] k))⁻¹ * x, ?_⟩
  simpa only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc] using hx.mapDomain_inv_mul_mul g

/-- **Stability under Frobenius.** Let `F` be a point of `J` normalizing the torus and the image of
`N`, and let `γ` lie in the coset of `F` under `N`. Then the action of `F` on the characters of the
torus preserves the real parts of the conjugacy class of `γ`. -/
theorem HasConjRealPart.comp_normalizerCharacterHom {hπf : Function.Surjective (π.comp f)}
    (h : HasConjRealPart ι q f π γ ν) (F : normalizerPoints (π.comp f) hπf)
    (hF : (F : WithConv (H →ₐ[k] k)) ∈ Subgroup.normalizer ((mapDomain (A := k) f).range : Set _))
    (hγ : γ * (F : WithConv (H →ₐ[k] k))⁻¹ ∈ (mapDomain (A := k) f).range) :
    HasConjRealPart ι q f π γ
      (ν.comp (normalizerCharacterHom (π.comp f) hπf F).toMonoidHom.toAdditive) := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := hγ
  -- As `γ` commutes with `γ_ss`, conjugating by `F⁻¹ x` is the same as conjugating by `F⁻¹ x γ`.
  obtain ⟨z, hz⟩ : (F : WithConv (H →ₐ[k] k))⁻¹ * mapDomain f (x * y) * F ∈
      (mapDomain (A := k) f).range :=
    (Subgroup.mem_normalizer_iff''.mp hF _).mp ⟨x * y, rfl⟩
  have hc : Commute (Point.semisimplePart k H k γ) γ :=
    Point.commute_semisimplePart_left_of_commute k H k (.refl γ)
  refine ⟨z, ?_⟩
  convert hx.inv_mul_mul F using 1
  rw [hz, map_mul, hy]
  calc _ = (F : WithConv (H →ₐ[k] k))⁻¹ * mapDomain f x *
        (γ * Point.semisimplePart k H k γ * γ⁻¹) * (mapDomain f x)⁻¹ * F := by group
    _ = _ := by rw [← hc.eq, mul_inv_cancel_right]; group

section Eigenvalue

variable {V : Type u} [AddCommGroup V] [Module k V] [Comodule k H V]

/-- **Weights of eigenvalues.** Let `ν` be a real part of the conjugacy class of `γ`. Every
eigenvalue of `γ` on a representation of `J` has `ι`-weight `2 ν(x)` relative to `q`, for some
weight `x` of the torus on the representation. -/
theorem HasConjRealPart.exists_iotaWeight_eq (h : HasConjRealPart ι q f π γ ν) {μ : k}
    (hμ : (Comodule.basePointsRepresentation (R := k) (H := H) V γ).HasEigenvalue μ) :
    ∃ x, weightSpace V (π.comp f).toCoalgHom x ≠ ⊥ ∧ iotaWeight ι q μ = 2 * ν (.ofMul x) := by
  obtain ⟨x, hx⟩ := h
  exact hx.exists_iotaWeight_eq
    ((hasEigenvalue_basePointsRepresentation_conj_semisimplePart_iff _ _ _ _).mpr hμ)

/-- **Integrality of the weights of the eigenvalues.** Let `ν` be a real part of the conjugacy class
of `γ`. All eigenvalues of `γ` on a representation of `J` have integral `ι`-weights relative to `q`
exactly when `2 ν` takes integral values at the weights of the torus on the representation. -/
theorem HasConjRealPart.forall_exists_iotaWeight_eq_intCast_iff [IsAlgClosed k]
    [FiniteDimensional k V] (h : HasConjRealPart ι q f π γ ν) :
    (∀ μ, (Comodule.basePointsRepresentation (R := k) (H := H) V γ).HasEigenvalue μ →
      ∃ n : ℤ, iotaWeight ι q μ = n) ↔
        ∀ x, weightSpace V (π.comp f).toCoalgHom x ≠ ⊥ → ∃ n : ℤ, 2 * ν (.ofMul x) = n := by
  obtain ⟨x, hx⟩ := h
  simpa only [hasEigenvalue_basePointsRepresentation_conj_semisimplePart_iff, iotaWeight_def] using
    hx.forall_hasEigenvalue_iff (V := V) fun c ↦ ∃ n : ℤ, 2 * c = n

/-- If `0` is a real part of the conjugacy class of `γ`, then the eigenvalues of `γ` on every
representation of `J` are `ι`-pure of weight `0`. -/
theorem HasConjRealPart.isIotaPure_zero (h : HasConjRealPart ι q f π γ 0) {μ : k}
    (hμ : (Comodule.basePointsRepresentation (R := k) (H := H) V γ).HasEigenvalue μ) :
    IsIotaPure ι q 0 μ := by
  obtain ⟨x, -, hx⟩ := h.exists_iotaWeight_eq hμ
  rw [isIotaPure_iff]
  exact ⟨Comodule.ne_zero_of_hasEigenvalue_basePointsRepresentation hμ, by simpa using hx⟩

/-- **Temperedness.** Let `ν` be a real part of the conjugacy class of `γ`, and suppose that the
weights of the torus on a representation of `J` generate the character group. This holds for a
faithful representation of `J` if the torus is a closed subgroup of `J`, that is, if `π.comp f` is
surjective. Then all eigenvalues of `γ` on the representation are `ι`-pure of weight `0` exactly
when `ν` is `0`. -/
theorem HasConjRealPart.forall_isIotaPure_zero_iff_eq_zero [IsAlgClosed k] [FiniteDimensional k V]
    (h : HasConjRealPart ι q f π γ ν)
    (hV : Subgroup.closure {x | weightSpace V (π.comp f).toCoalgHom x ≠ ⊥} = ⊤) :
    (∀ μ, (Comodule.basePointsRepresentation (R := k) (H := H) V γ).HasEigenvalue μ →
      IsIotaPure ι q 0 μ) ↔ ν = 0 := by
  obtain ⟨x, hx⟩ := h
  simp only [← hx.forall_isIotaPure_zero_iff_eq_zero hV,
    hasEigenvalue_basePointsRepresentation_conj_semisimplePart_iff]

end Eigenvalue

end Basic

section MaximalTorus

variable {k : Type u} [Field k] [IsAlgClosed k] {K : FiniteTypeCommHopfAlgCat.{u, u} k}
  {H : Type u} [CommRing H] [_root_.HopfAlgebra k H] {X : Type v} [CommGroup X]
  {ι : k →+* ℂ} {q : ℝ} {f : H →ₐc[k] K} {π : K →ₐc[k] MonoidAlgebra k X}
  {hπ : Function.Surjective π} {γ : WithConv (H →ₐ[k] k)} {ν ν' : Additive X →+ ℝ}

/-- **Existence of real parts.** Let `T` be a maximal torus of `N`. If a nonzero power of the point
`γ` of `J` comes from `N`, for instance if `N` is a normal subgroup of finite index, then the
conjugacy class of `γ` has a real part along `T`. -/
theorem exists_hasConjRealPart
    (hT : HopfIdeal.IsMaximalTorus k K.obj (HopfIdeal.kerOfSurjective π hπ)) {m : ℕ} (hm : m ≠ 0)
    (hγ : γ ^ m ∈ (mapDomain (A := k) f).range) : ∃ ν, HasConjRealPart ι q f π γ ν := by
  obtain ⟨y, hy⟩ := hγ
  obtain ⟨n, hn, x, hx⟩ := hT.exists_mul_pow_mul_inv_mem (isSemisimplePoint_semisimplePart y)
  obtain ⟨t, ht⟩ := (HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range π hπ _).le hx
  have hs : mapDomain f (Point.semisimplePart k K k y) = Point.semisimplePart k H k γ ^ m := by
    rw [← Point.semisimplePart_pow, ← hy, Point.semisimplePart_mapDomain]
  obtain ⟨ν, hν⟩ := (exists_hasRealPart_iff ι q (π.comp f)
    (s := mapDomain f x * Point.semisimplePart k H k γ * (mapDomain f x)⁻¹)).mpr
      ⟨m * n, mul_ne_zero hm hn, t, by
        rw [mapDomain_comp, MonoidHom.comp_apply, ht, conj_pow, pow_mul, ← hs]
        simp only [map_mul, map_pow, map_inv]⟩
  exact ⟨ν, x, hν⟩

/-- **The real parts of a conjugacy class form one orbit of the Weyl group.** Let `N` be a closed
subgroup of `J` and let `T` be a maximal torus of `N`. If `ν` is a real part of the conjugacy class
of `γ`, then the real parts of this class are the conjugates of `ν` under the Weyl group of `T` in
`N`. -/
theorem HasConjRealPart.hasConjRealPart_iff_exists_mem_weylGroup
    (hT : HopfIdeal.IsMaximalTorus k K.obj (HopfIdeal.kerOfSurjective π hπ))
    (hf : Function.Surjective f) (h : HasConjRealPart ι q f π γ ν) :
    HasConjRealPart ι q f π γ ν' ↔
      ∃ w ∈ weylGroup π hπ, ν'.comp (MonoidHom.toAdditive w.toMonoidHom) = ν := by
  refine ⟨fun h' ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := h
    obtain ⟨y, hy⟩ := h'
    obtain ⟨n, hn, t, ht, hν⟩ := (hasRealPart_iff ι q _).mp hx
    obtain ⟨m, hm, u, hu, hν'⟩ := (hasRealPart_iff ι q _).mp hy
    have hrange (t : WithConv (MonoidAlgebra k X →ₐ[k] k)) : mapDomain π t ∈
        CommHopfAlgCat.quotientPointsSubgroup K.obj (HopfIdeal.kerOfSurjective π hπ)
          (CommAlgCat.of k k) :=
      (HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range π hπ _).ge ⟨t, rfl⟩
    -- The torus points `t ^ m` and `u ^ n` are conjugates of the same power of `γ_ss`.
    have htu : y * x⁻¹ * mapDomain π (t ^ m) * (y * x⁻¹)⁻¹ = mapDomain π (u ^ n) := by
      apply mapDomain_injective_of_surjective f hf
      rw [mapDomain_comp, MonoidHom.comp_apply, conj_pow] at ht hu
      simp only [map_mul, map_inv, map_pow, ← ht, ← hu, conj_pow, ← pow_mul, mul_comm m n]
      group
    -- So they are conjugate under the normalizer of the torus.
    obtain ⟨g, hg, hgt⟩ := hT.exists_mem_stabilizer_forall_mul_mul_inv_eq
      (Set.singleton_subset_iff.mpr (hrange (t ^ m)))
      (Set.forall_mem_singleton.mpr (htu ▸ hrange (u ^ n)))
    have hg' : g ∈ normalizerPoints π hπ := (mem_normalizerPoints π hπ g).mpr
      ((HopfIdeal.smul_eq_conjugate ..).symm.trans (MulAction.mem_stabilizer_iff.mp hg))
    refine ⟨_, (mem_weylGroup_iff_exists_normalizerCharacterHom_eq π hπ).mpr ⟨⟨g, hg'⟩, rfl⟩, ?_⟩
    have key := (hasRealPart_mapDomain ι q π (u ^ n)).inv_mul_mul (hπ := hπ) ⟨g, hg'⟩
    rw [← htu, ← hgt _ rfl, show g⁻¹ * (g * mapDomain π (t ^ m) * g⁻¹) * g =
      mapDomain π (t ^ m) by group] at key
    have := key.unique (mapDomain_injective_of_surjective π hπ) (hasRealPart_mapDomain ι q π _)
    simp only [charOfPoint_convPow, realPart_pow, ← hν, ← hν', smul_smul, mul_comm m n,
      AddMonoidHom.smul_comp] at this
    exact smul_right_injective _ (mul_ne_zero hn hm) this
  · rintro ⟨w, hw, rfl⟩
    convert h.comp_of_mem_weylGroup (inv_mem hw) using 1
    ext x
    simp

end MaximalTorus

end TauCeti.DiagonalizableGroup
