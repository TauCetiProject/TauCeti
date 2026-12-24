/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.FiniteAdeleRing.SinglePlace
public import TauCeti.NumberTheory.HeckeRing.GLn.LowerTriCosets
public import TauCeti.RepresentationTheory.HeckeOperator.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Product

/-!
# The Hecke element `h_v` of `GL₂` over the finite adeles

Let `R` be a Dedekind domain with fraction field `K`, for instance the ring of integers of a number
field, `v` a finite place, `𝒪_v ⊆ K_v` the completions, and `U` a mixed `K₀`/`K₁` level of
`GL₂(𝔸_f)` (`IsDedekindDomain.FiniteAdeleRing.mixedLevel`). For a unit `π` of `K_v`, the **Hecke
element** `h_v` (`IsDedekindDomain.FiniteAdeleRing.heckeElement K v π`) is `diag(π, 1)` placed at
`v`, with `1` at every other place (`IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionGL`). It is
multiplicative in `π`, with determinant the idele `π` at `v`
(`IsDedekindDomain.FiniteAdeleRing.det_heckeElement`). For `π` a uniformizer its double coset
`U h_v U` indexes the Hecke operator `T_v` at the places outside the level.

* The double coset `U h_v U` does not depend on the uniformizer: changing `π` by a unit `u` of
  `𝒪_v` multiplies `h_v` on the left by `diag(u, 1)` placed at `v`, which lies in `U`
  (`IsDedekindDomain.FiniteAdeleRing.doubleCoset_heckeElement_eq_of_associated`).
* At a place outside the level, where the local factor of `U` is `GL₂(𝒪_v)`, the double coset of
  `h_v` for a uniformizer `π` is the disjoint union of the cosets `x U` for `x` the matrices
  `!![1, 0; α, π]`, with `α` running over representatives of the residue field of `𝒪_v`, and
  `diag(π, 1)`, all placed at `v` (`IsDedekindDomain.FiniteAdeleRing.isCosetSystem_heckeElement`).
  This is the local decomposition `TauCeti.isCosetSystem_diagGL` of
  `GL₂(𝒪_v) diag(π, 1) GL₂(𝒪_v)`, placed at `v`
  (`IsDedekindDomain.FiniteAdeleRing.isCosetSystem_ofAdicCompletionGL`).
* So `U h_v U` is the union of `q_v + 1` cosets of `U`, where `q_v` is the size of the residue
  field (`IsDedekindDomain.FiniteAdeleRing.relIndex_heckeElement`), and on the `U`-fixed vectors
  of a representation `ρ` of `GL₂(𝔸_f)` the double coset operator
  `Representation.doubleCosetOperator` of `h_v`, the action of `T_v`, is
  `φ ↦ ρ(h_v) φ + ∑_α ρ(!![1, 0; α, π]) φ`
  (`IsDedekindDomain.FiniteAdeleRing.doubleCosetOperator_heckeElement_apply`).

## Main definitions

* `IsDedekindDomain.FiniteAdeleRing.heckeElement K v`: the homomorphism sending `π` to the element
  `diag(π, 1)` placed at `v`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.doubleCoset_heckeElement_eq_of_associated`,
  `IsDedekindDomain.FiniteAdeleRing.doubleCoset_heckeElement_eq_of_irreducible`: the double coset
  of `h_v` under a mixed level does not depend on the uniformizer.
* `IsDedekindDomain.FiniteAdeleRing.isCosetSystem_heckeElement`: the `q_v + 1` cosets of the double
  coset of `h_v` at a place outside the level.
* `IsDedekindDomain.FiniteAdeleRing.relIndex_heckeElement`: their number is `q_v + 1`.
* `IsDedekindDomain.FiniteAdeleRing.doubleCosetOperator_heckeElement_apply`: the double coset
  operator of `h_v` on fixed vectors.

## References

* H. Jacquet and R. P. Langlands, *Automorphic forms on `GL(2)`*, Lecture Notes in Math. 114,
  §2, for the compact subgroups of `GL₂` over a local field.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM 228, §5.2, for the
  decomposition of the `T_p` double coset.
-/

public section
noncomputable section

open TauCeti IsLocalRing Matrix DoubleCoset Function
open scoped Pointwise

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-! ### The Hecke element -/

variable (K) in
/-- The **Hecke element `h_v`** of `GL₂(𝔸_f)` at a finite place `v`, for a unit `π` of `K_v`: the
matrix `diag(π, 1)` placed at `v`, with `1` at every other place, as a group homomorphism in `π`.
For `π` a uniformizer, its double coset under a level whose local factor at `v` is `GL₂(𝒪_v)`
indexes the Hecke operator `T_v`. -/
def heckeElement (v : HeightOneSpectrum R) : (v.adicCompletion K)ˣ →* GL (Fin 2) 𝔸ᶠ[R, K] where
  toFun π := ofAdicCompletionGL K v (GeneralLinearGroup.diagonal ![π, 1])
  map_one' := by
    rw [show ![(1 : (v.adicCompletion K)ˣ), 1] = 1 from
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩), map_one, map_one]
  map_mul' π π' := by
    rw [← map_mul, ← map_mul]
    congr 2
    funext i
    fin_cases i <;> simp

variable (K) in
/-- `h_v` is `diag(π, 1)` placed at `v`. -/
theorem heckeElement_def (v : HeightOneSpectrum R) (π : (v.adicCompletion K)ˣ) :
    heckeElement K v π = ofAdicCompletionGL K v (GeneralLinearGroup.diagonal ![π, 1]) :=
  (rfl)

/-- The component of `h_v` at `v` is `diag(π, 1)`. -/
@[simp]
theorem map_proj_heckeElement_self (v : HeightOneSpectrum R) (π : (v.adicCompletion K)ˣ) :
    GeneralLinearGroup.map (proj K v : 𝔸ᶠ[R, K] →+* v.adicCompletion K) (heckeElement K v π) =
      GeneralLinearGroup.diagonal ![π, 1] :=
  map_proj_ofAdicCompletionGL_self v _

/-- The component of `h_v` at a place `u ≠ v` is `1`. -/
@[simp]
theorem map_proj_heckeElement_of_ne {u v : HeightOneSpectrum R} (h : u ≠ v)
    (π : (v.adicCompletion K)ˣ) :
    GeneralLinearGroup.map (proj K u : 𝔸ᶠ[R, K] →+* u.adicCompletion K) (heckeElement K v π) = 1 :=
  map_proj_ofAdicCompletionGL_of_ne h _

/-- The determinant of `h_v` is the finite idele with component `π` at `v` and `1` elsewhere. -/
@[simp]
theorem det_heckeElement (v : HeightOneSpectrum R) (π : (v.adicCompletion K)ˣ) :
    GeneralLinearGroup.det (heckeElement K v π) = unitsOfAdicCompletion K v π := by
  simp [heckeElement_def]

/-! ### Independence of the uniformizer -/

/-- **The double coset of `h_v` depends only on `π` up to units of `𝒪_v`.** If `ϖ` and `ϖ'` are
associated elements of `𝒪_v` with images `π` and `π'` in `K_v`, then `h_v` for `π` and for `π'`
have the same double coset under any mixed level `U`: `diag(π', 1) = diag(u, 1) diag(π, 1)` for a
unit `u` of `𝒪_v`, and `diag(u, 1)` placed at `v` lies in `U`. -/
theorem doubleCoset_heckeElement_eq_of_associated {v : HeightOneSpectrum R}
    {ϖ ϖ' : v.adicCompletionIntegers K} (h : Associated ϖ ϖ') {π π' : (v.adicCompletion K)ˣ}
    (hπ : algebraMap _ (v.adicCompletion K) ϖ = π) (hπ' : algebraMap _ (v.adicCompletion K) ϖ' = π')
    (n : HeightOneSpectrum R →₀ ℕ) (T : Set (HeightOneSpectrum R)) :
    doubleCoset (heckeElement K v π') (mixedLevel K n T : Set (GL (Fin 2) 𝔸ᶠ[R, K]))
        (mixedLevel K n T) =
      doubleCoset (heckeElement K v π) (mixedLevel K n T) (mixedLevel K n T) := by
  obtain ⟨u, rfl⟩ := h
  have hu : π' = Units.map (v.adicCompletionIntegers K).subtype u * π :=
    Units.ext (by simp [← hπ, ← hπ', mul_comm])
  have hmem : heckeElement K v (Units.map (v.adicCompletionIntegers K).subtype u) ∈
      mixedLevel K n T := by
    rw [heckeElement_def]
    convert ofAdicCompletionGL_diagonal_mem_mixedLevel u n T using 2
    rw [map_diagGL]
    congr 1
    funext i
    fin_cases i <;> simp
  exact doubleCoset_eq_of_mem (mem_doubleCoset.2
    ⟨_, hmem, 1, one_mem _, by rw [mul_one, hu, map_mul]⟩)

/-- **The double coset of `h_v` does not depend on the uniformizer.** For uniformizers `ϖ` and `ϖ'`
of `𝒪_v` with images `π` and `π'` in `K_v`, `h_v` for `π` and for `π'` have the same double coset
under any mixed level. -/
theorem doubleCoset_heckeElement_eq_of_irreducible {v : HeightOneSpectrum R}
    {ϖ ϖ' : v.adicCompletionIntegers K} (hϖ : Irreducible ϖ) (hϖ' : Irreducible ϖ')
    {π π' : (v.adicCompletion K)ˣ} (hπ : algebraMap _ (v.adicCompletion K) ϖ = π)
    (hπ' : algebraMap _ (v.adicCompletion K) ϖ' = π') (n : HeightOneSpectrum R →₀ ℕ)
    (T : Set (HeightOneSpectrum R)) :
    doubleCoset (heckeElement K v π') (mixedLevel K n T : Set (GL (Fin 2) 𝔸ᶠ[R, K]))
        (mixedLevel K n T) =
      doubleCoset (heckeElement K v π) (mixedLevel K n T) (mixedLevel K n T) :=
  doubleCoset_heckeElement_eq_of_associated
    (IsDiscreteValuationRing.associated_of_irreducible _ hϖ hϖ') hπ hπ' n T

/-! ### The operator `T_v` -/

/-- **The local factor at a place outside the level.** If the depth at `v` is `0`, a matrix placed
at `v` lies in the mixed level exactly when it lies in `GL₂(𝒪_v)`. -/
theorem ofAdicCompletionGL_mem_mixedLevel_iff_of_eq_zero {n : HeightOneSpectrum R →₀ ℕ}
    {T : Set (HeightOneSpectrum R)} {v : HeightOneSpectrum R} (hv : n v = 0)
    {g : GL (Fin 2) (v.adicCompletion K)} :
    ofAdicCompletionGL K v g ∈ mixedLevel K n T ↔
      g ∈ HeckeRing.GLn.integralGL (v.adicCompletionIntegers K) (v.adicCompletion K) (Fin 2) := by
  rw [ofAdicCompletionGL_mem_mixedLevel_iff, hv, localLevel0_zero, localLevel1_zero,
    and_iff_left_of_imp fun h _ ↦ h]
  -- `algebraMap 𝒪_v K_v` is by definition the inclusion `(v.adicCompletionIntegers K).subtype`
  rfl

variable {n : HeightOneSpectrum R →₀ ℕ} {T : Set (HeightOneSpectrum R)} {v : HeightOneSpectrum R}
  {ϖ : v.adicCompletionIntegers K} {π : (v.adicCompletion K)ˣ} {ι : Type*}
  {α : ι → v.adicCompletionIntegers K}

/-- **The cosets of the double coset of `h_v` outside the level.** Let the depth at `v` be `0`,
let `ϖ` be a uniformizer of `𝒪_v` with image `π` in `K_v`, and let the residues of the `α i`
modulo `ϖ` enumerate the residue field without repetition. Then for `U` the mixed level, the
cosets `x U` for `x` the matrices `!![1, 0; α i, π]` and `diag(π, 1)` placed at `v` are distinct
and their union is `U h_v U`. -/
theorem isCosetSystem_heckeElement (hv : n v = 0) (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (v.adicCompletion K) ϖ = π)
    (hα : Bijective fun i ↦ Ideal.Quotient.mk (Ideal.span {ϖ}) (α i)) :
    (mixedLevel K n T).IsCosetSystem (mixedLevel K n T) (heckeElement K v π) fun o : Option ι ↦
      ofAdicCompletionGL K v (o.elim (GeneralLinearGroup.diagonal ![π, 1]) fun i ↦
        GeneralLinearGroup.map (algebraMap _ (v.adicCompletion K))
            (transvectionUnit (one_ne_zero : (1 : Fin 2) ≠ 0) (α i)) *
          GeneralLinearGroup.diagonal ![1, π]) := by
  have : (Ideal.span {ϖ}).IsMaximal := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
    ▸ maximalIdeal.isMaximal _
  exact isCosetSystem_ofAdicCompletionGL
    (fun _ ↦ ofAdicCompletionGL_mem_mixedLevel_iff_of_eq_zero hv)
    (fun _ hk ↦ ofAdicCompletionGL_map_proj_mem_mixedLevel hk v) (isCosetSystem_diagGL hπ hα)

/-- **The double coset of `h_v` outside the level is the union of `q_v + 1` cosets.** If the depth
at `v` is `0`, the residue field of `𝒪_v` is finite with `q_v` elements and `π` is the image of a
uniformizer, then `[U : U ∩ h_v U h_v⁻¹] = q_v + 1` for the mixed level `U`: this is the number of
cosets `x U` contained in `U h_v U`. -/
theorem relIndex_heckeElement [Finite (ResidueField (v.adicCompletionIntegers K))] (hv : n v = 0)
    (hϖ : Irreducible ϖ) (hπ : algebraMap _ (v.adicCompletion K) ϖ = π) :
    (ConjAct.toConjAct (heckeElement K v π) • mixedLevel K n T).relIndex (mixedLevel K n T) =
      Nat.card (ResidueField (v.adicCompletionIntegers K)) + 1 := by
  -- the residue field is the quotient by `ϖ`, enumerated by any choice of representatives
  have e : (v.adicCompletionIntegers K ⧸ Ideal.span {ϖ}) ≃
      ResidueField (v.adicCompletionIntegers K) :=
    (Ideal.quotEquivOfEq
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ).symm).toEquiv
  have : Finite (v.adicCompletionIntegers K ⧸ Ideal.span {ϖ}) := .of_equiv _ e.symm
  have hα : Bijective fun q : v.adicCompletionIntegers K ⧸ Ideal.span {ϖ} ↦
      Ideal.Quotient.mk (Ideal.span {ϖ}) q.out := by
    simp only [Ideal.Quotient.mk_out]
    exact bijective_id
  rw [← (isCosetSystem_heckeElement (T := T) hv hϖ hπ hα).natCard_eq_relIndex, Finite.card_option,
    Nat.card_congr e]

/-- **The operator `T_v` on fixed vectors.** Let the depth at `v` be `0`, let `π` be the image of a
uniformizer `ϖ` of `𝒪_v`, and let the residues of the finitely many `α i` modulo `ϖ` enumerate the
residue field without repetition. On a vector `φ` fixed by the mixed level `U`, the double coset
operator of `U h_v U` is `φ ↦ ρ(h_v) φ + ∑ᵢ ρ(x_i) φ`, for `x_i` the matrix `!![1, 0; α i, π]`
placed at `v`. -/
theorem doubleCosetOperator_heckeElement_apply {A W : Type*} [CommSemiring A] [AddCommMonoid W]
    [Module A W] (ρ : Representation A (GL (Fin 2) 𝔸ᶠ[R, K]) W) [Finite ι] (hv : n v = 0)
    (hϖ : Irreducible ϖ) (hπ : algebraMap _ (v.adicCompletion K) ϖ = π)
    (hα : Bijective fun i ↦ Ideal.Quotient.mk (Ideal.span {ϖ}) (α i)) {φ : W}
    (hφ : φ ∈ Representation.weightSpace (ρ.comp (mixedLevel K n T).subtype) 1) :
    ρ.doubleCosetOperator (mixedLevel K n T) (heckeElement K v π) φ =
      ρ (heckeElement K v π) φ + ∑ᶠ i, ρ (ofAdicCompletionGL K v
        (GeneralLinearGroup.map (algebraMap _ (v.adicCompletion K))
            (transvectionUnit (one_ne_zero : (1 : Fin 2) ≠ 0) (α i)) *
          GeneralLinearGroup.diagonal ![1, π])) φ := by
  rw [Representation.doubleCosetOperator_apply_eq_finsum_of_isCosetSystem
    (isCosetSystem_heckeElement hv hϖ hπ hα) hφ, finsum_option (Set.toFinite _)]
  simp only [Option.elim_none, Option.elim_some, heckeElement_def]

end IsDedekindDomain.FiniteAdeleRing
