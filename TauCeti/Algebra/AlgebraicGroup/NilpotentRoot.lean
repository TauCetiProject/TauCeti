/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Convolution
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Dynamics.Newton
import Mathlib.RingTheory.Bialgebra.TensorProduct

/-!
# Roots of the points of an affine group that are congruent to the identity

Let `G` be an affine monoid scheme over `R` with coordinate bialgebra `H`, let `A` be a commutative
`R`-algebra, `I` a nilpotent ideal of `A` and `r` a natural number that is invertible in `A`. This
file proves that each point `g` of `G(A)` with `g ≡ 1` modulo `I` has exactly one `r`-th root
`h` in `G(A)` with `h ≡ 1` modulo `I`. No smoothness and no finiteness condition is necessary.

The proof takes the root in the convolution algebra of all linear maps from `H` to `A`. This algebra
is not commutative, but an element that is nilpotent up to `1` has a unique `r`-th root of the same
type in each algebra in which `r` is invertible. The uniqueness in the convolution algebra of
`H ⊗ H` then shows that the root is a homomorphism of algebras.

Fargues and Scholze use this formal `r`-th root map for an action of a cyclic group of prime order
`r` on `G`: it gives an equivariant retraction of the formal completion of the space of cocycles
onto the fixed locus.

## Main results

* `TauCeti.existsUnique_isNilpotent_sub_one_and_pow_eq`: the unique root in an algebra.
* `TauCeti.Bialgebra.existsUnique_pow_eq_of_sub_mem`: the unique root of a point.
* `TauCeti.Bialgebra.eq_one_of_pow_eq_one_of_sub_mem`: a point with trivial `r`-th power that is
  congruent to the identity is the identity.
* `TauCeti.Bialgebra.apply_eq_self_of_apply_pow_eq`: the root map is equivariant, so the root of a
  fixed point is a fixed point.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Lemma VIII.5.16](https://arxiv.org/abs/2102.13459)
-/

public section

open scoped TensorProduct IsMulCommutative
open Polynomial

namespace TauCeti

section Algebra

variable {K E : Type*} [CommRing K] [Ring E] [Algebra K E] {r : ℕ}

private theorem isNilpotent_pow_sub_one {v : E} (hv : IsNilpotent (v - 1)) (n : ℕ) :
    IsNilpotent (v ^ n - 1) := by
  rw [← geom_sum_mul]
  refine Commute.isNilpotent_mul_left (Commute.sum_left _ _ _ fun i _ ↦ ?_) hv
  exact (Commute.pow_self v i).sub_right (Commute.one_right _)

/-- The unique root in a commutative algebra, from Newton's method. -/
private theorem existsUnique_root_of_comm {S : Type*} [CommRing S] (hr : IsUnit (r : S)) {u : S}
    (hu : IsNilpotent (u - 1)) : ∃! v : S, IsNilpotent (v - 1) ∧ v ^ r = u := by
  have h := Polynomial.existsUnique_nilpotent_sub_and_aeval_eq_zero (R := S) (S := S)
    (P := X ^ r - C u) (x := 1) (by simpa [← isNilpotent_neg_iff (x := u - 1)] using hu)
    (by simpa [derivative_X_pow] using hr)
  simpa [← isNilpotent_neg_iff (x := _ - (1 : S)), sub_eq_zero] using h

/-- **Roots of elements that are nilpotent up to `1`.** Let `r` be invertible in `K`, and let `u` be
an element of a `K`-algebra `E` such that `u - 1` is nilpotent. Then there is exactly one `v` in `E`
such that `v ^ r = u` and `v - 1` is nilpotent. The algebra `E` need not be commutative. -/
theorem existsUnique_isNilpotent_sub_one_and_pow_eq (hr : IsUnit (r : K)) {u : E}
    (hu : IsNilpotent (u - 1)) : ∃! v : E, IsNilpotent (v - 1) ∧ v ^ r = u := by
  -- In the commutative algebra that `w` generates, each such element `u` has a unique root.
  have key (w : E) (u : Algebra.adjoin K {w}) (hu : IsNilpotent ((u : E) - 1)) :
      ∃! v : Algebra.adjoin K {w}, IsNilpotent ((v : E) - 1) ∧ v ^ r = u := by
    have hval (v : Algebra.adjoin K {w}) : IsNilpotent ((v : E) - 1) ↔ IsNilpotent (v - 1) :=
      IsNilpotent.map_iff (f := (Algebra.adjoin K {w}).val) Subtype.val_injective (r := v - 1)
    have hr' : IsUnit (r : Algebra.adjoin K {w}) := by
      simpa using hr.map (algebraMap K (Algebra.adjoin K {w}))
    simp only [hval] at hu ⊢
    exact existsUnique_root_of_comm (S := Algebra.adjoin K {w}) hr' hu
  obtain ⟨v, ⟨hv, hvu⟩, -⟩ := key u ⟨u, Algebra.self_mem_adjoin_singleton K u⟩ hu
  replace hvu : (v : E) ^ r = u := congrArg Subtype.val hvu
  refine ⟨v, ⟨hv, hvu⟩, fun w ⟨hw, hwu⟩ ↦ ?_⟩
  -- Both `w` and `v` are in the algebra that `w` generates.
  let w' : Algebra.adjoin K {w} := ⟨w, Algebra.self_mem_adjoin_singleton K w⟩
  have hle : Algebra.adjoin K {u} ≤ Algebra.adjoin K {w} :=
    Algebra.adjoin_singleton_le (hwu ▸ pow_mem w'.property r)
  have h := (key w (w' ^ r) (by simpa [w', hwu] using hu)).unique (y₁ := w')
    (y₂ := ⟨v, hle v.property⟩) ⟨hw, rfl⟩ ⟨hv, Subtype.ext (hvu.trans hwu.symm)⟩
  exact congrArg Subtype.val h

end Algebra

namespace Bialgebra

variable {R H A : Type*} [CommRing R] [CommRing A] [Algebra R A] {I : Ideal A} {r : ℕ}

section Coalgebra

variable {C : Type*} [AddCommGroup C] [Module R C] [Coalgebra R C]

/-- The values of a convolution product. -/
private theorem mul_apply_mem {J : Ideal A} {f g : WithConv (C →ₗ[R] A)} (hf : ∀ x, f x ∈ I)
    (hg : ∀ x, g x ∈ J) (x : C) : (f * g) x ∈ I * J := by
  rw [(Coalgebra.Repr.arbitrary R x).convMul_apply]
  exact Submodule.sum_mem _ fun i _ ↦ Ideal.mul_mem_mul (hf _) (hg _)

/-- A linear map with values in a nilpotent ideal is nilpotent for the convolution product. -/
private theorem isNilpotent_of_forall_mem (hI : IsNilpotent I) {f : WithConv (C →ₗ[R] A)}
    (hf : ∀ x, f x ∈ I) : IsNilpotent f := by
  obtain ⟨n, hn⟩ := hI
  have h (m : ℕ) : ∀ x, (f ^ m) x ∈ I ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ]
      exact mul_apply_mem ih hf
  refine ⟨n, ?_⟩
  ext x
  simpa [hn] using h n x

/-- Composition with a homomorphism of coalgebras, as a homomorphism of convolution rings. -/
private noncomputable def compCoalgHom {D : Type*} [AddCommGroup D] [Module R D] [Coalgebra R D]
    (φ : D →ₗc[R] C) : WithConv (C →ₗ[R] A) →+* WithConv (D →ₗ[R] A) where
  toFun f := WithConv.toConv (f.ofConv ∘ₗ φ.toLinearMap)
  map_one' := congrArg WithConv.toConv (LinearMap.convOne_comp_coalgHom φ)
  map_mul' f g := congrArg WithConv.toConv (LinearMap.convMul_comp_coalgHom_distrib f g φ)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Composition with a homomorphism of algebras, as a homomorphism of convolution rings. -/
private noncomputable def algHomComp {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) :
    WithConv (C →ₗ[R] A) →+* WithConv (C →ₗ[R] B) where
  toFun f := WithConv.toConv (φ.toLinearMap ∘ₗ f.ofConv)
  map_one' := congrArg WithConv.toConv (LinearMap.algHom_comp_convOne φ)
  map_mul' f g := congrArg WithConv.toConv (LinearMap.algHom_comp_convMul_distrib φ f g)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

/-- The function `x ⊗ y ↦ f x * f y` for a linear map `f`. -/
private noncomputable def square (f : WithConv (C →ₗ[R] A)) : WithConv (C ⊗[R] C →ₗ[R] A) :=
  algHomComp (Algebra.TensorProduct.lmul' R)
    (WithConv.toConv (TensorProduct.map f.ofConv f.ofConv))

private theorem square_tmul (f : WithConv (C →ₗ[R] A)) (x y : C) :
    square f (x ⊗ₜ y) = f x * f y := by
  change Algebra.TensorProduct.lmul' R (f x ⊗ₜ[R] f y) = _
  simp

private theorem square_pow (f : WithConv (C →ₗ[R] A)) (n : ℕ) : square (f ^ n) = square f ^ n := by
  rw [square, square, ← map_pow]
  congr 1
  induction n with
  | zero =>
    ext x y
    simp [Algebra.TensorProduct.one_def, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, smul_smul, mul_comm]
  | succ n ih => rw [pow_succ, pow_succ, ← ih, TensorProduct.map_convMul_map]

/-- An `r`-th root of `f` that is nilpotent up to `1` is congruent to `1` if `f` is so. -/
private theorem sub_one_mem_of_pow (hr : IsUnit (r : A)) {f v : WithConv (C →ₗ[R] A)}
    (hf : ∀ x, (f - 1) x ∈ I) (hv : IsNilpotent (v - 1)) (hvf : v ^ r = f) (x : C) :
    (v - 1) x ∈ I := by
  let π : WithConv (C →ₗ[R] A) →+* WithConv (C →ₗ[R] A ⧸ I) := algHomComp (Ideal.Quotient.mkₐ R I)
  have hπ (w : WithConv (C →ₗ[R] A)) (x : C) : π w x = Ideal.Quotient.mk I (w x) := rfl
  have hπf : π f = 1 := by
    rw [← sub_eq_zero, ← map_one π, ← map_sub]
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hf x)
  have hr' : IsUnit (r : A ⧸ I) := by simpa using hr.map (Ideal.Quotient.mk I)
  have h : π v = 1 := (existsUnique_isNilpotent_sub_one_and_pow_eq (K := A ⧸ I)
    (u := (1 : WithConv (C →ₗ[R] A ⧸ I))) hr' (by simp)).unique
      ⟨by simpa using hv.map π, by rw [← map_pow, hvf, hπf]⟩ ⟨by simp, one_pow r⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← hπ, map_sub, h, map_one, sub_self]
  rfl

end Coalgebra

variable [CommRing H] [Bialgebra R H]

/-- A point that is congruent to the identity is nilpotent up to `1` in the convolution algebra. -/
private theorem isNilpotent_toLinearMap_sub_one (hI : IsNilpotent I) {g : WithConv (H →ₐ[R] A)}
    (hg : ∀ x, g x - algebraMap R A (Coalgebra.counit x) ∈ I) :
    IsNilpotent (WithConv.toConv g.ofConv.toLinearMap - 1) :=
  isNilpotent_of_forall_mem hI hg

/-- The root in the convolution algebra is multiplicative. -/
private theorem root_map_mul (hI : IsNilpotent I) (hr : IsUnit (r : A)) {g : WithConv (H →ₐ[R] A)}
    {v : WithConv (H →ₗ[R] A)} (hvI : ∀ x, (v - 1) x ∈ I)
    (hvg : v ^ r = WithConv.toConv g.ofConv.toLinearMap) (x y : H) :
    v (x * y) = v x * v y := by
  let μ : WithConv (H →ₗ[R] A) →+* WithConv (H ⊗[R] H →ₗ[R] A) :=
    compCoalgHom (Bialgebra.mulCoalgHom R H)
  have hμ (w : WithConv (H →ₗ[R] A)) (x y : H) : μ w (x ⊗ₜ y) = w (x * y) := rfl
  have hsq : ∀ t, (square v - 1) t ∈ I := fun t ↦ by
    induction t with
    | add s t hs ht => simpa only [map_add] using I.add_mem hs ht
    | tmul x y =>
      have h : (square v - 1) (x ⊗ₜ y) = (v - 1) x * v y +
          algebraMap R A (Coalgebra.counit x) * (v - 1) y := by
        change square v (x ⊗ₜ y) - algebraMap R A (Coalgebra.counit (x ⊗ₜ[R] y)) =
          (v x - algebraMap R A (Coalgebra.counit x)) * v y +
            algebraMap R A (Coalgebra.counit x) * (v y - algebraMap R A (Coalgebra.counit y))
        rw [square_tmul, TensorProduct.counit_tmul, smul_eq_mul, map_mul]
        ring
      rw [h]
      exact I.add_mem (I.mul_mem_right _ (hvI x)) (I.mul_mem_left _ (hvI y))
  have hu : μ (v ^ r) = square (v ^ r) := by
    rw [hvg]
    ext x y
    change _ = square _ (x ⊗ₜ y)
    rw [square_tmul]
    exact map_mul g.ofConv x y
  have hnil : IsNilpotent (μ v - 1) := by
    simpa using (isNilpotent_of_forall_mem hI hvI).map μ
  have hsqnil := isNilpotent_of_forall_mem hI hsq
  have hunil : IsNilpotent (μ (v ^ r) - 1) := by
    rw [map_pow]
    exact isNilpotent_pow_sub_one hnil r
  have h := (existsUnique_isNilpotent_sub_one_and_pow_eq (K := A) hr hunil).unique
    ⟨hnil, (map_pow μ v r).symm⟩ ⟨hsqnil, (square_pow v r).symm.trans hu.symm⟩
  rw [← hμ, h, square_tmul]

/-- **The formal `r`-th root.** Let `I` be a nilpotent ideal of `A` and let `r` be invertible in
`A`. Each `A`-point `g` of an affine monoid scheme that is congruent to the identity modulo `I` has
exactly one `r`-th root that is congruent to the identity modulo `I`. -/
theorem existsUnique_pow_eq_of_sub_mem (hI : IsNilpotent I) (hr : IsUnit (r : A))
    {g : WithConv (H →ₐ[R] A)} (hg : ∀ x, g x - algebraMap R A (Coalgebra.counit x) ∈ I) :
    ∃! h : WithConv (H →ₐ[R] A),
      (∀ x, h x - algebraMap R A (Coalgebra.counit x) ∈ I) ∧ h ^ r = g := by
  obtain ⟨v, ⟨hv, hvg⟩, huniq⟩ := existsUnique_isNilpotent_sub_one_and_pow_eq (K := A) hr
    (isNilpotent_toLinearMap_sub_one hI hg)
  have hvI := sub_one_mem_of_pow hr hg hv hvg
  have hmul := root_map_mul hI hr hvI hvg
  have hone : v 1 = 1 := by
    obtain ⟨n, hn⟩ := hI
    have hnil : IsNilpotent (v 1 - 1) := ⟨n, by
      have h := Ideal.pow_mem_pow (hvI 1) n
      rw [hn] at h
      simpa using h⟩
    have hunit : IsUnit (v 1) := by simpa using hnil.isUnit_add_one
    exact hunit.mul_left_cancel (by rw [← hmul, mul_one, mul_one])
  refine ⟨WithConv.toConv (AlgHom.ofLinearMap v.ofConv hone hmul), ⟨hvI, ?_⟩,
    fun h ⟨hh, hhg⟩ ↦ ?_⟩
  · refine WithConv.ofConv_injective (AlgHom.toLinearMap_injective
      (WithConv.toConv_injective ((AlgHom.toLinearMap_convPow _ r).trans hvg)))
  · refine WithConv.ofConv_injective (AlgHom.toLinearMap_injective
      (WithConv.toConv_injective (huniq _ ⟨isNilpotent_toLinearMap_sub_one hI hh, ?_⟩)))
    rw [← AlgHom.toLinearMap_convPow, hhg]

/-- Two points that are congruent to the identity are equal if their `r`-th powers are equal. -/
theorem eq_of_pow_eq_pow_of_sub_mem (hI : IsNilpotent I) (hr : IsUnit (r : A))
    {g h : WithConv (H →ₐ[R] A)} (hg : ∀ x, g x - algebraMap R A (Coalgebra.counit x) ∈ I)
    (hh : ∀ x, h x - algebraMap R A (Coalgebra.counit x) ∈ I) (hgh : g ^ r = h ^ r) : g = h := by
  have hgn := isNilpotent_toLinearMap_sub_one hI hg
  refine WithConv.ofConv_injective (AlgHom.toLinearMap_injective (WithConv.toConv_injective
    ((existsUnique_isNilpotent_sub_one_and_pow_eq (K := A) hr
      (isNilpotent_pow_sub_one hgn r)).unique ⟨hgn, rfl⟩
        ⟨isNilpotent_toLinearMap_sub_one hI hh, ?_⟩)))
  rw [← AlgHom.toLinearMap_convPow, ← AlgHom.toLinearMap_convPow, hgh]

/-- **No torsion of invertible order near the identity.** A point that is congruent to the identity
modulo a nilpotent ideal and whose `r`-th power is the identity is the identity, if `r` is
invertible in `A`. -/
theorem eq_one_of_pow_eq_one_of_sub_mem (hI : IsNilpotent I) (hr : IsUnit (r : A))
    {g : WithConv (H →ₐ[R] A)} (hg : ∀ x, g x - algebraMap R A (Coalgebra.counit x) ∈ I)
    (h : g ^ r = 1) : g = 1 :=
  eq_of_pow_eq_pow_of_sub_mem hI hr hg (by simp) (by rw [h, one_pow])

/-- **The root map is equivariant.** Let `Φ` be an endomorphism of the monoid of `A`-points, for
example from an endomorphism of the monoid scheme or of the algebra `A`. If `h` and `Φ h` are
congruent to the identity and `Φ` fixes `h ^ r`, then `Φ` fixes `h`. -/
theorem apply_eq_self_of_apply_pow_eq (hI : IsNilpotent I) (hr : IsUnit (r : A))
    (Φ : WithConv (H →ₐ[R] A) →* WithConv (H →ₐ[R] A)) {h : WithConv (H →ₐ[R] A)}
    (hh : ∀ x, h x - algebraMap R A (Coalgebra.counit x) ∈ I)
    (hΦ : ∀ x, Φ h x - algebraMap R A (Coalgebra.counit x) ∈ I) (hfix : Φ (h ^ r) = h ^ r) :
    Φ h = h :=
  eq_of_pow_eq_pow_of_sub_mem hI hr hΦ hh ((map_pow Φ h r).symm.trans hfix)

end Bialgebra

end TauCeti
