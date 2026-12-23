/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.DoubleCoset.StrictlyDominant
public import TauCeti.NumberTheory.HeckeRing.Algebra
public import TauCeti.NumberTheory.HeckeRing.GLn.FiniteAdeleRing.Regular
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place

/-!
# Hecke elements that are strictly dominant at a place

Let `K` be the fraction field of a Dedekind domain `R`, let `w` be a finite place, and let
`(H, Δ)` be a Hecke pair in `GL_n(𝔸_f)`. An element `g` of `GL_n(𝔸_f)` is strictly dominant at `w`
if the inverse transpose of its component at `w` lies in `I₁ diag(s) I₁`, where `I₁` is the
pro-`p` Iwahori subgroup and the valuations of `s` are strictly increasing. The elements of the
Hecke ring that vanish outside the strictly dominant double cosets are closed under products; this
subalgebra is defined for any Dedekind domain. When the ring of integers `𝒪_w` of the completion at
`w` is compact (for example for number fields), they are regular: at `w` a strictly dominant matrix
is conjugate to a diagonal matrix with entries of distinct valuations. So all positive powers of
such an element are then regular.

## Main definitions

* `HeckeRing.strictlyDominantAt Δ H S w`: the elements of the Hecke ring supported on the double
  cosets that are strictly dominant at `w`, as a non-unital subalgebra.

## Main results

* `HeckeRing.isRegularHecke_of_mem_strictlyDominantAt`: strictly dominant elements are regular if
  `𝒪_w` is compact.
* `HeckeRing.isRegularHecke_pow_of_mem_strictlyDominantAt`: so are their positive powers, if `𝒪_w`
  is compact.

## Provenance

Adapted from `New.Variety.strictlyDominantAt`, `New.Variety.mul_mem_strictlyDominantAt`,
`New.Variety.isRegularHecke_of_strictlyDominantAt` and
`New.Variety.isRegularHecke_pow_succ_of_strictlyDominantAt` in
`src/Lib/Shimura/TraceFormula/TestFunction.lean` of the community repository
`https://github.com/leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0),
which descends from `https://github.com/lsernau/grh-lean`, Copyright 2026 Anthropic, PBC. The
source works with elements of the group ring over `ℂ` at a split place of a CM field; here the
elements lie in the Hecke ring of any Hecke pair over the finite adeles of any Dedekind domain.
-/

public section

open DoubleCoset IsDedekindDomain Matrix TauCeti

namespace HeckeRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {n : Type*} [Fintype n] [LinearOrder n]
  {Δ : Submonoid (GL n (FiniteAdeleRing R K))} {H : Subgroup (GL n (FiniteAdeleRing R K))}
  [IsHeckeTriple Δ H H] {S : Type*} [CommSemiring S]

variable (w : HeightOneSpectrum R) (Δ H S) in
/-- The elements of the Hecke ring that are nonzero only at double cosets all of whose elements `g`
are *strictly dominant at `w`*: the inverse transpose of the component of `g` at `w` lies in
`I₁ diag(s) I₁` for some `s` with strictly increasing valuations. To test one element of each double
coset, see `HeckeRing.mem_strictlyDominantAt_of_forall_exists`. -/
def strictlyDominantAt : NonUnitalSubalgebra S (HeckeRing Δ H S) where
  carrier := {f | ∀ ⦃D : HeckeCoset Δ H H⦄, f D ≠ 0 → ∀ g ∈ D.toSet,
    GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.map
      (FiniteAdeleRing.proj K w : FiniteAdeleRing R K →+* w.adicCompletion K) g) ∈
        strictlyDominant n (w.adicCompletionIntegers K)}
  zero_mem' D hD := absurd (HeckeCosetModule.zero_apply D) hD
  add_mem' {f g} hf hg D hD := by
    rw [HeckeCosetModule.add_apply] at hD
    by_cases hfD : f D = 0
    · exact hg fun hgD ↦ hD (by rw [hfD, hgD, add_zero])
    · exact hf hfD
  mul_mem' {f g} hf hg D hD x hx := by
    obtain ⟨D₁, D₂, h₁, h₂, x₁, hx₁, x₂, hx₂, rfl⟩ :=
      HeckeCosetModule.exists_mul_eq_of_mul_apply_ne_zero hD hx
    rw [map_mul, map_mul]
    exact mul_mem (hf h₁ x₁ hx₁) (hg h₂ x₂ hx₂)
  smul_mem' c f hf D hD := by
    rw [HeckeCosetModule.smul_apply] at hD
    exact hf (right_ne_zero_of_mul hD)

variable {w : HeightOneSpectrum R}

/-- Membership in `HeckeRing.strictlyDominantAt`. -/
theorem mem_strictlyDominantAt_iff {f : HeckeRing Δ H S} :
    f ∈ strictlyDominantAt Δ H S w ↔ ∀ ⦃D : HeckeCoset Δ H H⦄, f D ≠ 0 → ∀ g ∈ D.toSet,
      GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.map
        (FiniteAdeleRing.proj K w : FiniteAdeleRing R K →+* w.adicCompletion K) g) ∈
          strictlyDominant n (w.adicCompletionIntegers K) :=
  Iff.rfl

/-- If the components at `w` of the elements of `H` have inverse transpose in the pro-`p` Iwahori
subgroup, it is enough to test one element of each double coset. -/
theorem mem_strictlyDominantAt_of_forall_exists
    (hH : ∀ κ ∈ H, GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.map
      (FiniteAdeleRing.proj K w : FiniteAdeleRing R K →+* w.adicCompletion K) κ) ∈
        (iwahoriOne n (w.adicCompletionIntegers K)).map
          (GeneralLinearGroup.map (algebraMap (w.adicCompletionIntegers K) (w.adicCompletion K))))
    {f : HeckeRing Δ H S} (hf : ∀ ⦃D : HeckeCoset Δ H H⦄, f D ≠ 0 → ∃ g ∈ D.toSet,
      GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.map
        (FiniteAdeleRing.proj K w : FiniteAdeleRing R K →+* w.adicCompletion K) g) ∈
          strictlyDominant n (w.adicCompletionIntegers K)) :
    f ∈ strictlyDominantAt Δ H S w := by
  intro D hD x hx
  obtain ⟨g, hg, h⟩ := hf hD
  rw [HeckeCoset.toSet_eq_doubleCoset_rep] at hg hx
  rw [← doubleCoset_eq_of_mem hg] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_doubleCoset.1 hx
  obtain ⟨s, hs, hsg⟩ := mem_strictlyDominant_iff.1 h
  obtain ⟨c, hc, d, hd, h_eq⟩ := mem_doubleCoset.1 hsg
  refine mem_strictlyDominant_iff.2 ⟨s, hs, mem_doubleCoset.2
    ⟨_, mul_mem (hH a ha) hc, _, mul_mem hd (hH b hb), ?_⟩⟩
  rw [map_mul, map_mul, map_mul, map_mul, h_eq]
  simp only [mul_assoc]

/-- **Strictly dominant Hecke elements are regular.** If `f` is nonzero only at double cosets that
are strictly dominant at `w`, then `f` is regular, if `𝒪_w` is compact. -/
theorem isRegularHecke_of_mem_strictlyDominantAt [CompactSpace (w.adicCompletionIntegers K)]
    {f : HeckeRing Δ H S} (hf : f ∈ strictlyDominantAt Δ H S w) : IsRegularHecke f := by
  refine isRegularHecke_iff.2 fun D x y hD hy ↦ ?_
  have : CompactSpace (Valued.v (R := w.adicCompletion K)).valuationSubring :=
    inferInstanceAs (CompactSpace (w.adicCompletionIntegers K))
  have h := separable_charpoly_of_mem_strictlyDominant (hf hD _ hy)
  -- at `w`, the inverse transpose of `x⁻¹ y⁻¹ x` is conjugate to the transpose of `y`
  let π := GeneralLinearGroup.map (n := n)
    (FiniteAdeleRing.proj K w : FiniteAdeleRing R K →+* w.adicCompletion K)
  have h_comp : π (GeneralLinearGroup.map (algebraMap K (FiniteAdeleRing R K)) y) =
      GeneralLinearGroup.map (algebraMap K (w.adicCompletion K)) y := by
    refine Units.ext (Matrix.ext fun i j ↦ ?_)
    simp only [π, GeneralLinearGroup.map_apply]
    exact AlgHomClass.commutes (FiniteAdeleRing.proj K w) ((y : Matrix n n K) i j)
  have h_π : π (x⁻¹ * (GeneralLinearGroup.map (algebraMap K (FiniteAdeleRing R K)) y)⁻¹ * x) =
      (π x)⁻¹ * (GeneralLinearGroup.map (algebraMap K (w.adicCompletion K)) y)⁻¹ * π x := by
    rw [map_mul, map_mul, map_inv, map_inv, h_comp]
  have h_charpoly : (GeneralLinearGroup.inverseTranspose (π (x⁻¹ *
      (GeneralLinearGroup.map (algebraMap K (FiniteAdeleRing R K)) y)⁻¹ * x)) :
        Matrix n n (w.adicCompletion K)).charpoly =
      (y : Matrix n n K).charpoly.map (algebraMap K (w.adicCompletion K)) := by
    have h_val : (GeneralLinearGroup.inverseTranspose
        (GeneralLinearGroup.map (algebraMap K (w.adicCompletion K)) y)⁻¹ :
          Matrix n n (w.adicCompletion K)) =
        ((y : Matrix n n K).map (algebraMap K (w.adicCompletion K)))ᵀ := by
      simp only [GeneralLinearGroup.coe_inverseTranspose, inv_inv, GeneralLinearGroup.val_map_apply]
    rw [h_π, map_mul, map_mul, map_inv, Units.val_mul,
      Units.val_mul, coe_units_inv, charpoly_units_conj', h_val, charpoly_transpose, charpoly_map]
  rw [h_charpoly] at h
  exact (Polynomial.separable_map _).1 h

/-- **Positive powers of strictly dominant Hecke elements are regular** if `𝒪_w` is compact. -/
theorem isRegularHecke_pow_of_mem_strictlyDominantAt [CompactSpace (w.adicCompletionIntegers K)]
    {f : HeckeRing Δ H S} (hf : f ∈ strictlyDominantAt Δ H S w) {m : ℕ} (hm : m ≠ 0) :
    IsRegularHecke (f ^ m) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  clear hm
  refine isRegularHecke_of_mem_strictlyDominantAt (w := w) ?_
  induction m with
  | zero => simpa using hf
  | succ m ih =>
    rw [pow_succ]
    exact mul_mem ih hf

end HeckeRing
