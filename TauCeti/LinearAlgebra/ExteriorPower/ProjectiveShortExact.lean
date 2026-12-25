/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Equalizer
public import TauCeti.LinearAlgebra.ExteriorPower.FreeShortExact
public import TauCeti.LinearAlgebra.ExteriorPower.Invertible
public import TauCeti.LinearAlgebra.ExteriorPower.Prod.Top
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.Exact

/-!
# Determinants of exact sequences of finite projective modules

Let `0 → M → N → P → 0` be a short exact sequence of modules over a commutative ring `R`, with
maps `f : M → N` and `q : N → P`, where `M` and `P` are finite projective of constant ranks `n`
and `r`. The determinant of a finite projective module of constant rank is its top exterior power,
and this file constructs the canonical isomorphism

`⋀ⁿ M ⊗ ⋀ʳ P ≃ ⋀ⁿ⁺ʳ N`, `(m₁ ∧ ⋯ ∧ mₙ) ⊗ (p₁ ∧ ⋯ ∧ pᵣ) ↦ f m₁ ∧ ⋯ ∧ f mₙ ∧ z₁ ∧ ⋯ ∧ zᵣ`,

where `zⱼ` is any lift of `pⱼ` along `q` (`TauCeti.exteriorPower.shortExactEquivOfProjective`).
This is the exact-sequence additivity `det N ≃ det M ⊗ det P` of the determinant, with the factor
of the submodule first. It extends `TauCeti.exteriorPower.shortExactEquivOfBasis`, the comparison
for modules with finite bases, to modules that need not be free, and agrees with it whenever both
are defined.

The value on wedges does not depend on the lifts. In fact, as soon as `⋀ⁿ⁺¹ f = 0`, for instance if
`⋀ⁿ⁺¹ M = 0`, the wedge `f m₁ ∧ ⋯ ∧ f mₙ ∧ z₁ ∧ ⋯ ∧ zᵣ` is unchanged when the `zⱼ` move by vectors
in the image of `f` (`LinearMap.ιMulti_append_eq_of_sub_mem_range`): moving any one of them adds a
wedge of `n + 1` factors from the image of `f` and `r - 1` other factors. Up to sign, the `n + 1`
factors come first, and their wedge vanishes, as the image of an element of `⋀ⁿ⁺¹ M` under
`⋀ⁿ⁺¹ f = 0`.

To construct the isomorphism, the sequence is split, `N ≃ M × P`, which is possible since `P` is
projective. The exterior powers of `M` and `P` vanish above the degrees `n` and `r`, so the wedge
product `⋀ⁿ M ⊗ ⋀ʳ P → ⋀ⁿ⁺ʳ (M × P)` is an isomorphism (`TauCeti.exteriorPower.wedgeTensorEquiv`).
The wedge formula then shows that the result does not depend on the splitting, and characterizes
the isomorphism (`TauCeti.exteriorPower.shortExactEquivOfProjective_unique`).

## Main declarations

* `TauCeti.exteriorPower.shortExactEquivOfProjective`: the isomorphism `⋀ⁿ M ⊗ ⋀ʳ P ≃ ⋀ⁿ⁺ʳ N`.
* `TauCeti.exteriorPower.shortExactEquivOfProjective_tmul_ιMulti`: its value on wedges, for
  arbitrary lifts, and `TauCeti.exteriorPower.shortExactEquivOfProjective_unique`: this value
  determines it.
* `TauCeti.exteriorPower.shortExactEquivOfProjective_eq_shortExactEquivOfBasis`: for modules with
  finite bases, it is the comparison of `TauCeti.exteriorPower.shortExactEquivOfBasis`.
* `TauCeti.exteriorPower.map_comp_shortExactEquivOfProjective`: naturality with respect to maps of
  short exact sequences.
* `TauCeti.exteriorPower.shortExactEquivOfProjective_baseChange`: compatibility with base change
  along any commutative `R`-algebra.
* `TauCeti.exteriorPower.shortExactEquivOfProjective_inl_snd`: for the split sequence
  `M → M × P → P`, it is the wedge product `TauCeti.exteriorPower.wedgeTensor`, the ordered sum
  comparison.

## References

* C. A. Weibel, *The K-book*, Chapter I, §3 (determinants of finite projective modules, and
  `det N ≃ det M ⊗ det P` for a short exact sequence).
-/

public section

noncomputable section

open Module TensorProduct

namespace TauCeti.exteriorPower

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

section Projective

variable [Module.Finite R M] [Module.Projective R M] [Module.Finite R P] [Module.Projective R P]
  {n r : ℕ}

variable {f : M →ₗ[R] N} {q : N →ₗ[R] P} (hf : Function.Injective f) (he : Function.Exact f q)
  (hq : Function.Surjective q) (hM : ∀ p, rankAtStalk (R := R) M p = n)
  (hP : ∀ p, rankAtStalk (R := R) P p = r)

/-- For a short exact sequence `0 → M → N → P → 0` of modules over a commutative ring, with `M`
and `P` finite projective of constant ranks `n` and `r`, the canonical isomorphism
`⋀ⁿ M ⊗ ⋀ʳ P ≃ ⋀ⁿ⁺ʳ N`. It sends `(m₁ ∧ ⋯ ∧ mₙ) ⊗ (p₁ ∧ ⋯ ∧ pᵣ)` to
`f m₁ ∧ ⋯ ∧ f mₙ ∧ z₁ ∧ ⋯ ∧ zᵣ` for any lifts `zⱼ` of the `pⱼ`
(`TauCeti.exteriorPower.shortExactEquivOfProjective_tmul_ιMulti`), which determines it. -/
def shortExactEquivOfProjective : ⋀[R]^n M ⊗[R] ⋀[R]^r P ≃ₗ[R] ⋀[R]^(n + r) N :=
  (wedgeTensorEquiv R M P rfl
    (fun _ hi ↦ exteriorPower.subsingleton_of_rankAtStalk_lt fun p ↦ (hM p).trans_lt hi)
    (fun _ hj ↦ exteriorPower.subsingleton_of_rankAtStalk_lt fun p ↦ (hP p).trans_lt hj)).trans
    ((he.exists_linearEquiv_prod_of_projective hf hq).choose.symm.exteriorPower (n + r))

/-- The determinant comparison sends a wedge tensored with the wedge of quotient images to the
wedge of the submodule images followed by the arbitrary lifts. -/
@[simp]
theorem shortExactEquivOfProjective_tmul_ιMulti (v : Fin n → M) (z : Fin r → N) :
    shortExactEquivOfProjective hf he hq hM hP
        (_root_.exteriorPower.ιMulti R n v ⊗ₜ[R] _root_.exteriorPower.ιMulti R r (q ∘ z)) =
      _root_.exteriorPower.ιMulti R (n + r) (Fin.append (f ∘ v) z) := by
  have : Subsingleton (⋀[R]^(n + 1) M) :=
    exteriorPower.subsingleton_of_rankAtStalk_lt fun p ↦ by rw [hM]; omega
  simp only [shortExactEquivOfProjective, LinearEquiv.trans_apply, wedgeTensorEquiv_apply,
    wedgeTensor_tmul_ιMulti, LinearEquiv.exteriorPower_apply_ιMulti]
  have hs := (he.exists_linearEquiv_prod_of_projective hf hq).choose_spec
  generalize (he.exists_linearEquiv_prod_of_projective hf hq).choose = e at hs ⊢
  obtain ⟨hfe, hqe⟩ := hs
  -- The splitting lifts `q ∘ z` to `s ∘ q ∘ z`, with the section `s = e.symm ∘ inr`.
  have hcomp : e.symm ∘ (Fin.append (LinearMap.inl R M P ∘ v) (LinearMap.inr R M P ∘ (q ∘ z)) ∘
      Fin.cast rfl) = Fin.append (f ∘ v) (e.symm ∘ LinearMap.inr R M P ∘ q ∘ z) := by
    simp [Fin.comp_append, hfe, Function.comp_assoc]
  rw [hcomp]
  refine f.ιMulti_append_eq_of_sub_mem_range (Subsingleton.elim _ _) v fun j ↦ (he _).1 ?_
  have hqs : q (e.symm (0, q (z j))) = q (z j) := by simp [hqe]
  simp [hqs]

/-- The inverse determinant comparison separates the submodule wedge from the quotient wedge. -/
@[simp]
theorem shortExactEquivOfProjective_symm_ιMulti (v : Fin n → M) (z : Fin r → N) :
    (shortExactEquivOfProjective hf he hq hM hP).symm
        (_root_.exteriorPower.ιMulti R (n + r) (Fin.append (f ∘ v) z)) =
      _root_.exteriorPower.ιMulti R n v ⊗ₜ[R] _root_.exteriorPower.ιMulti R r (q ∘ z) :=
  (LinearEquiv.symm_apply_eq _).2 (shortExactEquivOfProjective_tmul_ιMulti hf he hq hM hP v z).symm

/-- The wedge formula determines the determinant comparison among all linear maps. -/
theorem shortExactEquivOfProjective_unique
    (φ : ⋀[R]^n M ⊗[R] ⋀[R]^r P →ₗ[R] ⋀[R]^(n + r) N)
    (h : ∀ (v : Fin n → M) (z : Fin r → N),
      φ (_root_.exteriorPower.ιMulti R n v ⊗ₜ[R] _root_.exteriorPower.ιMulti R r (q ∘ z)) =
        _root_.exteriorPower.ιMulti R (n + r) (Fin.append (f ∘ v) z)) :
    φ = shortExactEquivOfProjective hf he hq hM hP := by
  refine TensorProduct.ext (_root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦
    _root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun w ↦ ?_)))
  obtain ⟨z, rfl⟩ := hq.comp_left w
  simp [h]

/-- For modules with finite bases, the determinant comparison is the one of
`TauCeti.exteriorPower.shortExactEquivOfBasis`. -/
theorem shortExactEquivOfProjective_eq_shortExactEquivOfBasis (b : Basis (Fin n) R M)
    (c : Basis (Fin r) R P) :
    shortExactEquivOfProjective hf he hq hM hP = shortExactEquivOfBasis hf he hq b c :=
  shortExactEquivOfBasis_unique hf he hq b c _
    (shortExactEquivOfProjective_tmul_ιMulti hf he hq hM hP)

/-- The determinant comparison is natural with respect to maps of short exact sequences: for maps
`α`, `β`, `γ` of the three terms commuting with the maps of the sequences,
`⋀ β (comparison (a ⊗ b)) = comparison (⋀ α a ⊗ ⋀ γ b)`. -/
theorem map_comp_shortExactEquivOfProjective {M' N' P' : Type*} [AddCommGroup M'] [Module R M']
    [AddCommGroup N'] [Module R N'] [AddCommGroup P'] [Module R P'] [Module.Finite R M']
    [Module.Projective R M'] [Module.Finite R P'] [Module.Projective R P']
    {f' : M' →ₗ[R] N'} {q' : N' →ₗ[R] P'} (hf' : Function.Injective f')
    (he' : Function.Exact f' q') (hq' : Function.Surjective q')
    (hM' : ∀ p, rankAtStalk (R := R) M' p = n) (hP' : ∀ p, rankAtStalk (R := R) P' p = r)
    (α : M →ₗ[R] M') (β : N →ₗ[R] N') (γ : P →ₗ[R] P') (hα : β ∘ₗ f = f' ∘ₗ α)
    (hγ : q' ∘ₗ β = γ ∘ₗ q) :
    _root_.exteriorPower.map (n + r) β ∘ₗ (shortExactEquivOfProjective hf he hq hM hP).toLinearMap =
      (shortExactEquivOfProjective hf' he' hq' hM' hP').toLinearMap ∘ₗ
        TensorProduct.map (_root_.exteriorPower.map n α) (_root_.exteriorPower.map r γ) := by
  refine TensorProduct.ext (_root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦
    _root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun w ↦ ?_)))
  obtain ⟨z, rfl⟩ := hq.comp_left w
  have hγz : γ ∘ (q ∘ z) = q' ∘ (β ∘ z) := funext fun j ↦ (LinearMap.congr_fun hγ (z j)).symm
  have hα' (x : M) : β (f x) = f' (α x) := LinearMap.congr_fun hα x
  have hβ : β ∘ Fin.append (f ∘ v) z = Fin.append (f' ∘ (α ∘ v)) (β ∘ z) := by
    rw [Fin.comp_append]
    simp [Function.comp_def, hα']
  simp [hγz, hβ]

/-- The determinant comparison commutes with base change along any commutative `R`-algebra `A`:
under the identifications `A ⊗ ⋀[R]ᵏ X ≃ ⋀[A]ᵏ (A ⊗ X)` of `exteriorPower.baseChangeEquiv`, the
comparison of the base-changed sequence `0 → A ⊗ M → A ⊗ N → A ⊗ P → 0` is the base change of the
comparison. The base-changed sequence is again short exact (`P` is flat, and tensoring is right
exact), and its terms have the same constant ranks. -/
theorem shortExactEquivOfProjective_baseChange (A : Type*) [CommRing A] [Algebra R A]
    (a : ⋀[R]^n M) (b : ⋀[R]^r P) :
    shortExactEquivOfProjective (f := f.baseChange A) (q := q.baseChange A)
        (by simpa only [LinearMap.baseChange_eq_lTensor] using
          LinearMap.lTensor_injective_of_exact_of_flat q hq f hf he A)
        (by simpa only [LinearMap.baseChange_eq_lTensor] using lTensor_exact A he hq)
        (LinearMap.baseChange_surjective A hq)
        (fun p ↦ (rankAtStalk_baseChange p).trans (hM _))
        (fun p ↦ (rankAtStalk_baseChange p).trans (hP _))
        (_root_.exteriorPower.baseChangeEquiv R M A n (1 ⊗ₜ a) ⊗ₜ[A]
          _root_.exteriorPower.baseChangeEquiv R P A r (1 ⊗ₜ b)) =
      _root_.exteriorPower.baseChangeEquiv R N A (n + r)
        (1 ⊗ₜ shortExactEquivOfProjective hf he hq hM hP (a ⊗ₜ b)) := by
  have hfA : Function.Injective (f.baseChange A) := by
    simpa only [LinearMap.baseChange_eq_lTensor] using
      LinearMap.lTensor_injective_of_exact_of_flat q hq f hf he A
  have heA : Function.Exact (f.baseChange A) (q.baseChange A) := by
    simpa only [LinearMap.baseChange_eq_lTensor] using lTensor_exact A he hq
  -- Both sides are `R`-linear in `a ⊗ b`, so it suffices to compare them on wedges.
  refine LinearMap.congr_fun (M := ⋀[R]^n M ⊗[R] ⋀[R]^r P)
    (f := ((shortExactEquivOfProjective hfA heA (LinearMap.baseChange_surjective A hq)
        (fun p ↦ (rankAtStalk_baseChange p).trans (hM _))
        (fun p ↦ (rankAtStalk_baseChange p).trans (hP _))).toLinearMap ∘ₗ
      TensorProduct.map (_root_.exteriorPower.baseChangeEquiv R M A n).toLinearMap
        (_root_.exteriorPower.baseChangeEquiv R P A r).toLinearMap ∘ₗ
      (AlgebraTensorModule.distribBaseChange R A _ _).toLinearMap).restrictScalars R ∘ₗ
      TensorProduct.mk R A _ 1)
    (g := ((_root_.exteriorPower.baseChangeEquiv R N A (n + r)).toLinearMap.restrictScalars R ∘ₗ
      TensorProduct.mk R A _ 1) ∘ₗ (shortExactEquivOfProjective hf he hq hM hP).toLinearMap)
    ?_ (a ⊗ₜ b)
  refine TensorProduct.ext (_root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦
    _root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun w ↦ ?_)))
  obtain ⟨z, rfl⟩ := hq.comp_left w
  have hz : (fun j ↦ (1 : A) ⊗ₜ[R] q (z j)) = q.baseChange A ∘ fun j ↦ 1 ⊗ₜ z j :=
    funext fun j ↦ by simp
  have happ : (fun i ↦ (1 : A) ⊗ₜ[R] Fin.append (f ∘ v) z i) =
      Fin.append (f.baseChange A ∘ fun i ↦ 1 ⊗ₜ v i) fun j ↦ 1 ⊗ₜ z j := by
    simpa [Function.comp_def] using Fin.comp_append ((1 : A) ⊗ₜ[R] ·) (f ∘ v) z
  simp [hz, happ]

/-- For the split sequence `0 → M → M × P → P → 0`, the determinant comparison is the wedge product
`⋀ⁿ M ⊗ ⋀ʳ P → ⋀ⁿ⁺ʳ (M × P)` of the ordered sum, `a ⊗ b ↦ a ∧ b` with the factor of `M` first. -/
theorem shortExactEquivOfProjective_inl_snd (x : ⋀[R]^n M ⊗[R] ⋀[R]^r P) :
    shortExactEquivOfProjective LinearMap.inl_injective Function.Exact.inl_snd
        LinearMap.snd_surjective hM hP x = wedgeTensor R M P n r (n + r) rfl x := by
  have : Subsingleton (⋀[R]^(n + 1) M) :=
    exteriorPower.subsingleton_of_rankAtStalk_lt fun p ↦ by rw [hM]; omega
  refine (LinearMap.congr_fun (shortExactEquivOfProjective_unique _ _ _ hM hP
    (wedgeTensor R M P n r (n + r) rfl) fun v z ↦ ?_) x).symm
  rw [wedgeTensor_tmul_ιMulti, Fin.cast_refl, Function.comp_id]
  exact (LinearMap.inl R M P).ιMulti_append_eq_of_sub_mem_range (Subsingleton.elim _ _) v fun j ↦
    ⟨-(z j).1, by ext <;> simp⟩

end Projective

end TauCeti.exteriorPower
