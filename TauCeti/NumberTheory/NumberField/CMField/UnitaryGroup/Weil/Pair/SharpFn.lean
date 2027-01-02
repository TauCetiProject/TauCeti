/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.MatrixCoeff
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Reduction
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus.Coefficient
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.WeilAction
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue.Level

/-!
# Sharp functions modulo a modulus

Let `E` be a CM field with Weil data `W`, `s`, `s′` sign vectors on finite types `n`, `n′`, `b` an
automorphic character of `U(1)`, and `𝔪` a conjugation-free modulus with residues
`R_𝔪 = Ô / 𝔪 Ô`, support `A` and principal level `K(𝔪) ≤ K₀`. For a function `Ψ` of `n′ × n`
matrices over `R_𝔪`, write `Ψ ⊗ vac` for the datum modulo `𝔪` of the Fock vacuum
(`TauCeti.WeilData.modDatum`).

`Ψ` is **sharp** for a subgroup `J` (`TauCeti.WeilData.IsSharpFn`) if `K(𝔪) ≤ J ≤ K₀`, `Ψ ≠ 0`, `J`
fixes `Ψ ⊗ vac` under `ω_{1,b}((1, k), 1)`, and for a fixed `n × n′` matrix `A` over `R_𝔪`, `A x` is
the reduction of an element of `J` whenever `Ψ(x) ≠ 0`.

Let `g` be integral off the places `A ∪ conj A`, but not in `J ∩ K₀`. Then the matrix coefficient
of `Ψ ⊗ vac` at `g` vanishes: the lift of `Ψ` and its translate `x ↦ lift Ψ(x g)` have disjoint
supports. At a common point `x`, both `x` and `x g` have integral left inverses at each place of
`A`, so `g` is integral there, hence in `K₀`; modulo `𝔪` it is then a quotient of reductions of
elements of `J`, so it lies in `J`. This is the support computation behind the sharpness of
`Ψ ⊗ vac`.

## Main definitions

* `TauCeti.WeilData.IsSharpFn`: sharp functions of matrices modulo `𝔪`.

## Main results

* `TauCeti.WeilData.IsSharpFn.weilMatrixCoeff_eq_zero`: the coefficient of `Ψ ⊗ vac` vanishes at
  the points integral off `A ∪ conj A` outside `J ∩ K₀`.

## Attribution

Adapted from `New.SiegelWeil.IsSharpFn` and the support lemmas of `New.SiegelWeil.IsSharpFn.isSharp`
in `src/Lib/SiegelWeil/RallisInner/SharpData.lean` of the
community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). Here the residues are `Ô / 𝔪 Ô`, and all
translates are handled at once by the Weil action on named data
(`TauCeti.WeilData.dataWeilRep_schrodingerOp`).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  [DecidableEq (InfinitePlace E)] {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)

/-- A function `Ψ` of `n′ × n` matrices of residues modulo `𝔪 Ô` is **sharp** for a subgroup `J`
of `G_f(n)`, relative to `b`, if `K(𝔪) ≤ J ≤ K₀`, `Ψ ≠ 0`, `J` fixes `Ψ ⊗ vac` under
`ω_{1,b}((1, k), 1)`, and for a fixed `n × n′` matrix `A` of residues, `A x` is the reduction
modulo `𝔪 Ô` of an element of `J` whenever `Ψ(x) ≠ 0`. Here `K(𝔪)` is the principal level and
`Ψ ⊗ vac` the datum modulo `𝔪` of the Fock vacuum. -/
structure IsSharpFn (s : n → ℤˣ) (s' : n' → ℤˣ) (b : normOneAutomorphicCharacters E)
    {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (J : Subgroup (finiteAdelicUnitaryGroup E n))
    (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ) : Prop where
  principalUnitaryLevel_le : principalUnitaryLevel E n 𝔪.finitePart ≤ J
  le_integralAdelicUnitaryGroup : J ≤ integralAdelicUnitaryGroup E n
  ne_zero : Ψ ≠ 0
  pairWeilRep_modDatum : ∀ k ∈ J,
    W.pairWeilRep s s' 1 b h₄ h₇ (adelicUnitaryGroup.ofFinite E s k, 1)
      (W.modDatum h𝔪 Ψ ReproducingModel.vacuum) = W.modDatum h𝔪 Ψ ReproducingModel.vacuum
  exists_reduction_eq_mul :
    ∃ A : Matrix n n' (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart), ∀ x, Ψ x ≠ 0 →
      ∃ (k : finiteAdelicUnitaryGroup E n) (hk : k ∈ J),
        (integralAdelicUnitaryReduction E n 𝔪.finitePart ⟨k, le_integralAdelicUnitaryGroup hk⟩ :
          Matrix n n _) = A * of (Function.curry x)

variable {W h𝔪} {s : n → ℤˣ} {s' : n' → ℤˣ} {b : normOneAutomorphicCharacters E}
  {ζ₄ ζ₇ : E} {h₄ : IsPrimitiveRoot ζ₄ 4} {h₇ : IsPrimitiveRoot ζ₇ 7}
  {J : Subgroup (finiteAdelicUnitaryGroup E n)}
  {Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ}

/-! ### Supports of lifts -/

/-- Every matrix in the support of a sharp function has a left inverse. -/
theorem IsSharpFn.exists_mul_eq_one (hΨ : W.IsSharpFn h𝔪 s s' b h₄ h₇ J Ψ) {x} (hx : Ψ x ≠ 0) :
    ∃ L : Matrix n n' (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart),
      L * of (Function.curry x) = 1 := by
  obtain ⟨A, hA⟩ := hΨ.exists_reduction_eq_mul
  obtain ⟨k, hk, hred⟩ := hA x hx
  refine ⟨(↑(integralAdelicUnitaryReduction E n 𝔪.finitePart
    ⟨k, hΨ.le_integralAdelicUnitaryGroup hk⟩)⁻¹ : Matrix n n _) * A, ?_⟩
  rw [Matrix.mul_assoc, ← hred, ← Units.val_mul, inv_mul_cancel, Units.val_one]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [DecidableEq (InfinitePlace E)] in
/-- The entries of a matrix read as a vector on `n′ × n`. `Function.uncurry_apply_pair` does not
fire on matrices, whose type is not syntactically a function type; the equation holds by `rfl`. -/
private theorem uncurry_matrix_apply {α : Type*} (M : Matrix n' n α) (i : n') (j : n) :
    Function.uncurry M (i, j) = M i j :=
  rfl

omit [DecidableEq n'] [DecidableEq (InfinitePlace E)] in
/-- If the lift of `Ψ`, supported on matrices with a left inverse, does not vanish at `x` nor at
`x g`, then `g` is integral at the places of `𝔪`: `g = L (x g)` and `g⁻¹ = L′ x` at each such place,
for integral left inverses `L` of `x` and `L′` of `x g`. -/
private theorem mem_integralOn_of_integralBoxResidueLift_ne_zero
    (hΨ : ∀ r, Ψ r ≠ 0 → ∃ L : Matrix n n' (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart),
      L * of (Function.curry r) = 1)
    {g : finiteAdelicUnitaryGroup E n} {x : n' × n → 𝔸ᶠ[E]}
    (hx : integralBoxResidueLift (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) 𝔪.finitePart Ψ x ≠ 0)
    (hxg : integralBoxResidueLift (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) 𝔪.finitePart Ψ
      (Function.uncurry (of (Function.curry x) * ((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]))) ≠ 0) :
    g ∈ finiteAdelicUnitaryGroup.integralOn E n 𝔪.support := by
  refine finiteAdelicUnitaryGroup.mem_integralOn_iff.mpr fun w hw ↦
    (GeneralLinearGroup.mem_range_map_subtype_iff (w.adicCompletionIntegers E).toSubring).mpr ?_
  have hN := Ideal.le_of_dvd ((Modulus.mem_support_iff 𝔪 w).mp hw)
  obtain ⟨Y, L, hL, hY⟩ := exists_integral_mul_eq_one_of_integralBoxResidueLift_ne_zero hw hN hΨ hx
  obtain ⟨Y', L', hL', hY'⟩ :=
    exists_integral_mul_eq_one_of_integralBoxResidueLift_ne_zero hw hN hΨ hxg
  set σ := (w.adicCompletionIntegers E).subtype
  set gw := finiteAdelicUnitaryGroup.proj E n w g
  have hYg : Y'.map σ = Y.map σ * (gw : Matrix n n _) := by
    rw [hY, hY']
    ext i j
    simp only [map_apply, of_apply, Function.curry_apply, uncurry_matrix_apply,
      Matrix.mul_apply, map_sum, map_mul, gw, finiteAdelicUnitaryGroup.proj_apply, proj_apply]
  have hσ : (1 : Matrix n n _).map σ = 1 := Matrix.map_one _ (map_zero σ) (map_one σ)
  have h₁ : (gw : Matrix n n _) = (L * Y').map σ := by
    rw [Matrix.map_mul, hYg, ← Matrix.mul_assoc, ← Matrix.map_mul, hL, hσ, Matrix.one_mul]
  have h₂ : (↑gw⁻¹ : Matrix n n _) = (L' * Y).map σ := Units.inv_eq_of_mul_eq_one_left (by
    rw [Matrix.map_mul, Matrix.mul_assoc, ← hYg, ← Matrix.map_mul, hL', hσ])
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [h₁]
    exact ((L * Y') i j).property
  · rw [h₂]
    exact ((L' * Y) i j).property

/-- Let `Ψ` be sharp for `J`. If the lift of `Ψ` does not vanish at `x` nor at `x g` for `g ∈ K₀`,
then `g ∈ J`: modulo `𝔪`, `g` is a quotient of two reductions of elements of `J`. -/
private theorem IsSharpFn.mem_of_integralBoxResidueLift_ne_zero
    (hΨ : W.IsSharpFn h𝔪 s s' b h₄ h₇ J Ψ) {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ integralAdelicUnitaryGroup E n) {x : n' × n → 𝔸ᶠ[E]}
    (hx : integralBoxResidueLift (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) 𝔪.finitePart Ψ x ≠ 0)
    (hxg : integralBoxResidueLift (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) 𝔪.finitePart Ψ
      (Function.uncurry (of (Function.curry x) * ((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]))) ≠ 0) :
    g ∈ J := by
  obtain ⟨A, hA⟩ := hΨ.exists_reduction_eq_mul
  have hxB := not_not.mp (mt (integralBoxResidueLift_of_notMem _ _ Ψ) hx)
  have hxgB := not_not.mp (mt (integralBoxResidueLift_of_notMem _ _ Ψ) hxg)
  rw [integralBoxResidueLift_of_mem _ _ _ hxB] at hx
  rw [integralBoxResidueLift_of_mem _ _ _ hxgB] at hxg
  obtain ⟨k₁, hk₁, h₁⟩ := hA _ hx
  obtain ⟨k₂, hk₂, h₂⟩ := hA _ hxg
  -- The residue of `x g` is the residue of `x` times the reduction of `g`.
  have hres : of (Function.curry (integralBoxResidue _ 𝔪.finitePart ⟨_, hxgB⟩)) =
      of (Function.curry (integralBoxResidue _ 𝔪.finitePart ⟨x, hxB⟩)) *
        (integralAdelicUnitaryReduction E n 𝔪.finitePart ⟨g, hg⟩ : Matrix n n _) := by
    ext i j
    simp only [of_apply, Function.curry_apply, integralBoxResidue_apply, Matrix.mul_apply,
      integralAdelicUnitaryReduction_apply_apply]
    simp only [← map_mul, ← map_sum]
    refine congrArg _ (Subtype.ext ?_)
    simp [projectPlaces_eq_smul, uncurry_matrix_apply, Matrix.mul_apply, Finset.mul_sum,
      mul_assoc]
  rw [hres, ← Matrix.mul_assoc, ← h₁] at h₂
  -- `k₂⁻¹ (k₁ g)` reduces to `1`, so it lies in `K(𝔪) ≤ J`.
  have hred : integralAdelicUnitaryReduction E n 𝔪.finitePart
      (⟨k₂, hΨ.le_integralAdelicUnitaryGroup hk₂⟩⁻¹ *
        (⟨k₁, hΨ.le_integralAdelicUnitaryGroup hk₁⟩ * ⟨g, hg⟩)) = 1 := by
    rw [map_mul, map_mul, map_inv, inv_mul_eq_one]
    exact Units.ext (by rw [Units.val_mul]; exact h₂)
  have hmem := hΨ.principalUnitaryLevel_le (integralAdelicUnitaryReduction_eq_one_iff.mp hred)
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv] at hmem
  exact (mul_mem_cancel_left hk₁).mp ((mul_mem_cancel_left (inv_mem hk₂)).mp hmem)

/-- Let `Ψ` be sharp for `J`, and `g` integral off `A ∪ conj A` but not in `J ∩ K₀`, where `A` is
the support of `𝔪`. Then the lift of `Ψ` and its translate `x ↦ lift Ψ(x g)` have disjoint
supports. -/
private theorem IsSharpFn.conj_mul_eq_zero (hΨ : W.IsSharpFn h𝔪 s s' b h₄ h₇ J Ψ)
    {g : finiteAdelicUnitaryGroup E n} (hg : g ∈ finiteAdelicUnitaryGroup.integralOn E n
      ((𝔪.support : Set (HeightOneSpectrum (𝓞 E))) ∪ conjPlace ⁻¹' 𝔪.support)ᶜ)
    (hgJ : g ∉ J ⊓ integralAdelicUnitaryGroup E n) (x : n' × n → 𝔸ᶠ[E]) :
    conj (integralBoxResidueLift (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) 𝔪.finitePart Ψ x) *
      integralBoxResidueLift (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) 𝔪.finitePart Ψ
        (Function.uncurry (of (Function.curry x) * ((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]))) =
      0 := by
  by_contra h
  obtain ⟨hx, hxg⟩ := mul_ne_zero_iff.mp h
  replace hx := (map_ne_zero _).mp hx
  have hA := mem_integralOn_of_integralBoxResidueLift_ne_zero
    (fun r hr ↦ hΨ.exists_mul_eq_one hr) hx hxg
  have hK : g ∈ integralAdelicUnitaryGroup E n := by
    rw [← finiteAdelicUnitaryGroup.integralOn_univ, ← Set.compl_union_self
      ((𝔪.support : Set (HeightOneSpectrum (𝓞 E))) ∪ conjPlace ⁻¹' 𝔪.support),
      finiteAdelicUnitaryGroup.integralOn_union,
      finiteAdelicUnitaryGroup.integralOn_union_preimage_conjPlace]
    exact Subgroup.mem_inf.mpr ⟨hg, hA⟩
  exact hgJ ⟨hΨ.mem_of_integralBoxResidueLift_ne_zero hK hx hxg, hK⟩

/-! ### Coefficients of `Ψ ⊗ vac` -/

/-- `Ψ ⊗ vac` is named by the lift of `Ψ`. -/
private theorem modDatum_vacuum_eq
    (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ) :
    W.modDatum (ε := pairSigns s' s) h𝔪 Ψ ReproducingModel.vacuum =
      W.schrodingerOp (pairSigns s' s) h𝔪.indicatorOne_support_mul_star_eq_zero
        ⟨integralBoxResidueLift (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) 𝔪.finitePart Ψ,
          W.mem_range_schrodingerCombination h𝔪.indicatorOne_support_mul_star_eq_zero
            (isSchwartzBruhatAbove_integralBoxResidueLift _ 𝔪.finitePart_ne_bot Ψ)⟩
        (W.dataVacuum (pairSigns s' s)) := by
  rw [modDatum_vacuum]
  congr 2
  exact Subtype.ext (W.coe_integralBoxResidueLiftRange _ 𝔪.finitePart_ne_bot Ψ)

/-- Let `Ψ` be sharp for `J`, and `g` integral off `A ∪ conj A` but not in `J ∩ K₀`, where `A` is
the support of `𝔪`. Then the matrix coefficient of `Ψ ⊗ vac` at `g` vanishes. -/
theorem IsSharpFn.weilMatrixCoeff_eq_zero (hΨ : W.IsSharpFn h𝔪 s s' b h₄ h₇ J Ψ)
    {g : finiteAdelicUnitaryGroup E n} (hg : g ∈ finiteAdelicUnitaryGroup.integralOn E n
      ((𝔪.support : Set (HeightOneSpectrum (𝓞 E))) ∪ conjPlace ⁻¹' 𝔪.support)ᶜ)
    (hgJ : g ∉ J ⊓ integralAdelicUnitaryGroup E n) :
    W.weilMatrixCoeff s s' b h₄ h₇ (W.modDatum h𝔪 Ψ ReproducingModel.vacuum)
      (W.modDatum h𝔪 Ψ ReproducingModel.vacuum) (adelicUnitaryGroup.ofFinite E s g) = 0 := by
  have hc := h𝔪.indicatorOne_support_mul_star_eq_zero
  have hL := isSchwartzBruhatAbove_integralBoxResidueLift
    (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) 𝔪.finitePart_ne_bot Ψ
  -- `g` renames `lift Ψ` to `x ↦ lift Ψ(x g)`, whose support does not meet that of `lift Ψ`.
  have h₀ : localInner (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))
      (finiteVectorMeasure (𝓞 E) E (n' × n))
      (integralBoxResidueLift (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) 𝔪.finitePart Ψ)
      (fun x ↦ integralBoxResidueLift (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) 𝔪.finitePart Ψ
        ((adelicUnitaryGroup.finitePart E (pairSigns s' s)
          (adelicUnitaryGroup.onHom E s s' (adelicUnitaryGroup.ofFinite E s g, 1)))⁻¹ • x)) =
        0 := by
    -- Write the `T`-side point `1` as `ofFinite 1`, the form the translate lemma expects.
    rw [localInner_def, ← map_one (adelicUnitaryGroup.ofFinite E s')]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
    rw [adelicUnitaryGroup.finitePart_onHom_ofFinite_inv_smul_eq_uncurry]
    simpa using hΨ.conj_mul_eq_zero hg hgJ x
  rw [weilMatrixCoeff_def, modDatum_vacuum_eq, pairWeilRep_apply, map_smul,
    W.dataWeilRep_schrodingerOp h₄ h₇ hc hL, W.innerSL_schrodingerOp hc hL ?_, h₀, zero_mul,
    smul_zero]
  exact hL.comp_smul _

end TauCeti.WeilData
