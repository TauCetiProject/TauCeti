/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.AffineSpace.FrobeniusAxis
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Hom
public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Integrality
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.NewtonPoint
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ParabolicQuotient
import TauCeti.LinearAlgebra.AffineSpace.AffineMap
import TauCeti.LinearAlgebra.RootSystem.CoweightLattice
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Weyl.Displacement
import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.BaseChange

/-!
# Newton points of the Iwahori–Weyl group for an inner form of Frobenius

Let `P` be a root datum with a base `b`, and let the based automorphism `g` be the action of
Frobenius for a quasi-split reductive group. For an inner form of the group, Frobenius acts on the
apartment `V = ℚ ⊗ N` by an affine map `F` whose linear part is `v g`, with `v` in the Weyl group
`W`. It acts on the Iwahori–Weyl group `N ⋊ W` by the endomorphism `σ` that `F` realizes, and `F`
need not fix the origin.

This file determines which dominant vectors `ν` are Newton points of elements `w` of the
Iwahori–Weyl group whose translation part `w(0)` has a given class modulo the coroot lattice `ℤΦ^∨`.
Besides `g ν = ν`, the only condition is that

`w(0) + F(0) - ν ∈ ℤΦ^∨ + (1 - g) V + ∑ ℚ αⱼ^∨`,

where the last sum is over the simple coroots `αⱼ^∨` with `⟨ν, αⱼ⟩ = 0`. To realize a given `ν`, one
uses an element `u` of the stabilizer of `ν` in `W` such that `u g` has no nonzero fixed vector in
that last sum.

## Main definitions

* `RootPairing.IsInnerFrobenius P g σ F`: the affine map `F` of finite order realizes `σ`, its
  linear part is `v g` with `v` in the Weyl group, and the roots are integral at `F 0`.

## Main results

* `RootPairing.IsInnerFrobenius.of_eq_conjExtendedAffineWeylGroup`: the quasi-split case, for `g` of
  finite order.
* `RootPairing.IsInnerFrobenius.tmul_add_sub_dominantNewtonPoint_mem_displacementSubgroup`: for a
  based `g`, the dominant Newton point of every `w` satisfies the condition above.
* `RootPairing.IsInnerFrobenius.exists_dominantNewtonPoint_eq`: for a based `g`, every dominant `ν`
  with `g ν = ν` that satisfies the condition is the dominant Newton point of some `w`.

## References

* X. He, S. Nie, *On the acceptable elements*, Int. Math. Res. Not. 2018, §1 and §2.
* C.-L. Chai, *Newton polygons as lattice points*, Amer. J. Math. 122 (2000).
-/

public section

open Function Set Submodule TensorProduct TauCeti

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ M] [Module.Finite ℤ M]

/-- **Inner forms of an affine Frobenius.** Let `g` be an automorphism of the root datum `P`, for
instance the action of Frobenius for a quasi-split group. An affine map `F` of `ℚ ⊗ N` of finite
order realizes the endomorphism `σ` of the Iwahori–Weyl group `N ⋊ W` **as an inner form of `g`** if
its linear part is `v g` with `v` in the Weyl group, and if every root takes an integral value at
`F 0`. If the roots span `ℚ ⊗ M`, this says that `F` is `g` followed by an element of the extended
affine Weyl group of the adjoint group. In general it says so modulo the subspace of `ℚ ⊗ N` on
which all roots vanish; the component of `F 0` in that subspace is constrained only by the finite
order of `F`. -/
structure IsInnerFrobenius (P : RootPairing ι ℤ M N) (g : P.Aut)
    (σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup)
    (F : ℚ ⊗[ℤ] N →ᵃ[ℚ] ℚ ⊗[ℤ] N) : Prop extends
    P.extendedAffineWeylGroup.subtype.IsAffineFrobenius σ F where
  /-- The linear part of `F` is `v g` with `v` in the Weyl group. -/
  exists_linear_eq : ∃ v : (P.flip.baseChange ℚ).weylGroup, ∀ y,
    F.linear y = v • Equiv.baseChangeHom P.flip ℚ (Equiv.autFlip P g) • y
  /-- The roots take integral values at `F 0`. -/
  exists_coroot'_eq : ∀ i, ∃ n : ℤ, (P.flip.baseChange ℚ).coroot' i (F 0) = n

namespace IsInnerFrobenius

variable {P : RootPairing ι ℤ M N} {g : P.Aut}
  {σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup} {F : ℚ ⊗[ℤ] N →ᵃ[ℚ] ℚ ⊗[ℤ] N}

local notation "gQ" => Equiv.baseChangeHom P.flip ℚ (Equiv.autFlip P g)

/-- **The quasi-split case.** An automorphism `g` of finite order, acting linearly on `ℚ ⊗ N`,
realizes its own conjugation action on the Iwahori–Weyl group. -/
theorem of_eq_conjExtendedAffineWeylGroup (hg : IsOfFinOrder g)
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup g f) :
    P.IsInnerFrobenius g σ (DistribSMul.toLinearMap ℚ (ℚ ⊗[ℤ] N) gQ).toAffineMap where
  exists_iterate_eq_id := by
    obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
    refine ⟨n, hn.ne', funext fun y ↦ ?_⟩
    have h1 : (gQ ^ n) • y = y := by rw [← map_pow, ← map_pow, h, map_one, map_one, one_smul]
    have hcoe : ⇑(DistribSMul.toLinearMap ℚ (ℚ ⊗[ℤ] N) gQ).toAffineMap = (gQ • ·) :=
      funext fun y ↦ by simp
    simpa only [hcoe, smul_iterate, id_eq] using h1
  map_apply f y := by
    have hf (x : N) : (σ f).val (g.coweightEquiv.symm x) = g.coweightEquiv.symm (f.val x) := by
      rw [hσ, conjExtendedAffineWeylGroup_apply_coweightEquiv_symm]
    have h0 : (σ f).val 0 = g.coweightEquiv.symm (f.val 0) := by simpa using hf 0
    have hlin (x : N) :
        (σ f).val.linear (g.coweightEquiv.symm x) = g.coweightEquiv.symm (f.val.linear x) := by
      have h1 := hf x
      rw [(σ f).val.apply_eq_linear_add, f.val.apply_eq_linear_add, map_add _ (f.val.linear x),
        h0] at h1
      exact add_right_cancel h1
    have h (y : ℚ ⊗[ℤ] N) : (σ f).val.linear.toLinearMap.baseChange ℚ (gQ • y) =
        gQ • f.val.linear.toLinearMap.baseChange ℚ y := by
      induction y using TensorProduct.inductionOn with
      | tmul a x => simp [hlin]
      | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    rw [AffineMap.baseChange_apply, AffineMap.baseChange_apply]
    simp [h, h0]
  exists_linear_eq := ⟨1, fun y ↦ by simp⟩
  exists_coroot'_eq i := ⟨0, by simp⟩

/-- Every element `w` of the Iwahori–Weyl group has an admissible exponent: for some `n ≠ 0` with
`σⁿ w = w`, the `n`-th twisted norm of `w` is a translation. -/
theorem exists_isNormTranslation [Finite ι] (h : P.IsInnerFrobenius g σ F) (b : P.Base)
    (w : P.extendedAffineWeylGroup) :
    ∃ n x, P.extendedAffineWeylGroup.subtype.IsNormTranslation σ w n x := by
  have : P.IsReduced := b.isReduced
  have := P.finite_weylGroup_of_base b
  have : Module.IsReflexive ℤ N := .of_isPerfPair P.flip.toLinearMap
  have := HasUniqueDiv.of_isTorsionFree ℤ N
  exact RootPairing.exists_isNormTranslation (h.mem_periodicPts Subtype.val_injective w)

/-- The characterization of the Newton point of `w` by the axis of `w F`, in terms of the Weyl
group: if the linear parts of `F` and of `w` are `v g` and `w'`, then `w F` is the affine map
`y ↦ w' v g y + (w' F(0) + 1 ⊗ w(0))`. As in `MonoidHom.IsAffineFrobenius.newtonPoint_eq_iff`, `w`
must have an admissible exponent. -/
private theorem newtonPoint_eq_iff_smul (h : P.IsInnerFrobenius g σ F)
    {w : P.extendedAffineWeylGroup}
    (hw : ∃ n x, P.extendedAffineWeylGroup.subtype.IsNormTranslation σ w n x)
    {v w' : (P.flip.baseChange ℚ).weylGroup} (hv : ∀ y, F.linear y = v • gQ • y)
    (hw' : ∀ y, w.val.linear.toLinearMap.baseChange ℚ y = w' • y) {ν : ℚ ⊗[ℤ] N} :
    P.extendedAffineWeylGroup.subtype.newtonPoint σ w = ν ↔ w' • v • gQ • ν = ν ∧
      ∃ y, w' • v • gQ • y + (w' • F 0 + 1 ⊗ₜ w.val 0) = y + ν := by
  have hwF (y : ℚ ⊗[ℤ] N) : w.val.toAffineMap.baseChange ℚ (F y) =
      w' • v • gQ • y + (w' • F 0 + 1 ⊗ₜ w.val 0) := by
    rw [AffineMap.baseChange_apply, F.apply_eq_linear_add_apply_zero, ← hv, ← add_assoc, ← smul_add,
      ← hw']
    simp
  rw [h.newtonPoint_eq_iff hw]
  simp only [Subgroup.subtype_apply, hwF, hw', hv]

variable [Finite ι] [P.flip.IsReduced] {b : P.Base}

/-- **The Newton point is constrained by the Kottwitz class.** For an inner form `F` of the based
automorphism `g`, the dominant Newton point `ν` of `w` is fixed by `g`, and `w(0) + F(0) - ν` lies
in `ℤΦ^∨ + (1 - g) V + ∑ ℚ αⱼ^∨`, for the simple coroots `αⱼ^∨` with `⟨ν, αⱼ⟩ = 0`. -/
theorem tmul_add_sub_dominantNewtonPoint_mem_displacementSubgroup (h : P.IsInnerFrobenius g σ F)
    (hg : g ∈ b.basedAut) (w : P.extendedAffineWeylGroup) :
    gQ • b.dominantNewtonPoint σ w = b.dominantNewtonPoint σ w ∧
      1 ⊗ₜ w.val 0 + F 0 - b.dominantNewtonPoint σ w ∈
        (P.flip.baseChange ℚ).displacementSubgroup gQ (Subtype.val ''
          (P.flip.baseChange ℚ).wallIndices (b.flip.baseChange ℚ) (b.dominantNewtonPoint σ w)) := by
  have hgQ : gQ ∈ (b.flip.baseChange ℚ).basedAut :=
    (Base.baseChangeHom_mem_basedAut_iff ℚ).mpr (Base.autFlip_mem_basedAut_flip_iff.mpr hg)
  obtain ⟨v, hv⟩ := h.exists_linear_eq
  obtain ⟨w', hw'⟩ := P.exists_baseChange_linear_eq_weylGroup_smul ℚ w.property
  obtain ⟨hfix, y, hy⟩ := (h.newtonPoint_eq_iff_smul (h.exists_isNormTranslation b w) hv hw').mp rfl
  set ν₀ := P.extendedAffineWeylGroup.subtype.newtonPoint σ w
  -- Conjugate by an element `u` of the Weyl group which makes the Newton point dominant.
  obtain ⟨u, hu⟩ := (P.flip.baseChange ℚ).dominantRepresentative_mem_orbit (b.flip.baseChange ℚ) ν₀
  replace hu : u • ν₀ = b.dominantNewtonPoint σ w := by
    rw [Base.dominantNewtonPoint_def]
    exact hu
  have hconj (t : ℚ ⊗[ℤ] N) : (u * w' * v * ⟨gQ * u⁻¹ * gQ⁻¹,
      weylGroup_normal.conj_mem _ (inv_mem u.property) _⟩ : (P.flip.baseChange ℚ).weylGroup) •
        gQ • u • t = u • w' • v • gQ • t := by
    simp only [Subgroup.smul_def, ← mul_smul]
    congr 1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group
  have key := Base.sub_mem_displacementSubgroup_of_smul_smul_add_eq hgQ
    (b.dominantNewtonPoint_mem_dominantChamber σ w)
    (u := u * w' * v * ⟨gQ * u⁻¹ * gQ⁻¹, weylGroup_normal.conj_mem _ (inv_mem u.property) _⟩)
    (by rw [← hu, hconj, hfix]) (a := u • (w' • F 0 + 1 ⊗ₜ w.val 0)) (y := u • y)
    (by rw [hconj, ← smul_add, hy, smul_add, hu])
  refine ⟨key.1, ?_⟩
  -- The Weyl group moves the integral vectors `F 0` and `1 ⊗ w(0)` by elements of `ℤΦ^∨`.
  have h₁ := weylGroup.smul_sub_mem_rootSpan_int h.exists_coroot'_eq (u * w')
  have h₂ := weylGroup.smul_sub_mem_rootSpan_int (x := 1 ⊗ₜ w.val 0)
    (fun i ↦ ⟨P.flip.coroot' i (w.val 0), by simp⟩) u
  have hsum : 1 ⊗ₜ w.val 0 + F 0 - b.dominantNewtonPoint σ w =
      (u • (w' • F 0 + 1 ⊗ₜ w.val 0) - b.dominantNewtonPoint σ w) -
        (((u * w') • F 0 - F 0) + (u • (1 : ℚ) ⊗ₜ w.val 0 - 1 ⊗ₜ w.val 0)) := by
    rw [smul_add, mul_smul]
    abel
  rw [hsum]
  exact sub_mem key.2 (mem_displacementSubgroup_of_mem_rootSpan (add_mem h₁ h₂))

/-- **Realization of Newton points.** Let `F` be an inner form of the based automorphism `g`, and
let `ν` be dominant and fixed by `g`. If `x + F(0) - ν` lies in `ℤΦ^∨ + (1 - g) V + ∑ ℚ αⱼ^∨`, for
the simple coroots `αⱼ^∨` with `⟨ν, αⱼ⟩ = 0`, then `ν` is the dominant Newton point of an element of
the Iwahori–Weyl group whose translation part is `x` modulo the coroot lattice. -/
theorem exists_dominantNewtonPoint_eq (h : P.IsInnerFrobenius g σ F) (hg : g ∈ b.basedAut)
    {ν : ℚ ⊗[ℤ] N} (hν : ν ∈ dominantChamber (P.flip.baseChange ℚ) (b.flip.baseChange ℚ))
    (hgν : gQ • ν = ν) {x : N}
    (hx : 1 ⊗ₜ x + F 0 - ν ∈ (P.flip.baseChange ℚ).displacementSubgroup gQ
      (Subtype.val '' (P.flip.baseChange ℚ).wallIndices (b.flip.baseChange ℚ) ν)) :
    ∃ w : P.extendedAffineWeylGroup, w.val 0 - x ∈ P.corootSpan ℤ ∧
      b.dominantNewtonPoint σ w = ν := by
  have hgQ : gQ ∈ (b.flip.baseChange ℚ).basedAut :=
    (Base.baseChangeHom_mem_basedAut_iff ℚ).mpr (Base.autFlip_mem_basedAut_flip_iff.mpr hg)
  obtain ⟨v, hv⟩ := h.exists_linear_eq
  obtain ⟨u, hu, hfix⟩ := Base.exists_smul_eq_forall_exists_smul_smul_add_eq hgQ hν hgν
  obtain ⟨q, hq, e, s, hs, hsum⟩ := mem_displacementSubgroup.mp hx
  obtain ⟨y, hy⟩ := hfix e s hs
  obtain ⟨q', hq', rfl⟩ := mem_rootSpan_baseChange_iff.mp hq
  obtain ⟨z', hz', hz⟩ := mem_rootSpan_baseChange_iff.mp
    (weylGroup.smul_sub_mem_rootSpan_int h.exists_coroot'_eq (u * v⁻¹))
  -- The element `w` with linear part `u v⁻¹` and translation part `x - q' - z'`.
  obtain ⟨w, hwP, hw0, hlin⟩ := P.exists_mem_extendedAffineWeylGroup_baseChange_linear_eq_smul ℚ
    (u * v⁻¹) (x := x - q' - z') (by simp)
  refine ⟨⟨w, hwP⟩, ?_, ?_⟩
  · have h0 : w 0 - x = -(q' + z') := by
      rw [hw0]
      abel
    exact h0 ▸ neg_mem (add_mem hq' hz')
  have hnewton : P.extendedAffineWeylGroup.subtype.newtonPoint σ ⟨w, hwP⟩ = ν := by
    refine (h.newtonPoint_eq_iff_smul (h.exists_isNormTranslation b ⟨w, hwP⟩) hv hlin).mpr
      ⟨?_, y, ?_⟩
    · rw [mul_smul, inv_smul_smul, hgν, hu]
    · rw [mul_smul u v⁻¹ (v • _), inv_smul_smul, hw0, tmul_sub, tmul_sub, hz]
      refine Eq.trans ?_ (congrArg (· + ν) hy)
      rw [eq_sub_of_add_eq' hsum]
      abel
  rw [Base.dominantNewtonPoint_def, hnewton, dominantRepresentative_eq_self_iff.mpr hν]

end IsInnerFrobenius

end RootPairing
