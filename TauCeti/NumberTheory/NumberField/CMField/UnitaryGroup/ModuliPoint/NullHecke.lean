/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Infinitesimal.Tangent.NullFamily
public import TauCeti.NumberTheory.HeckeRing.GLn.FiniteAdeleRing.Regular
public import TauCeti.NumberTheory.HeckeRing.ToFunction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ModuliPoint.CountTerm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ModuliPoint.KugaSatoModel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ModuliPoint.Neat
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude.Hecke.DoubleCoset
public import Mathlib.Algebra.FreeAlgebra
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.FrameLatticeIndex
import TauCeti.NumberTheory.NumberField.CMType.SolutionLattice

/-!
# The Lefschetz count over marked pairs

Let `E` be a CM field with CM type `Φ` and base embedding `φ₀`, `K(𝔑)` the principal level of an
ideal `𝔑` in the unitary similitudes, `GU⁺` the similitudes with integral inverse, and `b` an
element of the Hecke ring of `(K(𝔑), GU⁺)` over `ℂ`, a function on `GL_n(𝔸_f)`.

For `α ∈ 𝓞_Eᶥ`, the weight `ω(P, μ) = [X^h] p_{2α, P, μ}` is the coefficient of `X^h` in the local
term (`TauCeti.localTerm`) at the multipliers `2α`. The element `b` is **`h`-null**
(`TauCeti.IsNullHecke`) if, when `b` is regular, the marked count terms of `(b, 1)`
(`TauCeti.countTerm` with the marked reflection) have finite support and, for every `α`, the marked
count terms of `(b, ω)` add up to `0`.

A system `θ(w, j)` of complex numbers, indexed by the safe places `w` and `j ∈ ℕ`, **occurs in
weight `h`** (`TauCeti.OccursInWeight`) if for every combination `p` of words in the `(w, j)` with
`p(θ) = 1`, some `b p(τ)` is not `h`-null, where `τ_{w,j}` are the Hecke elements at the safe places
(`TauCeti.tauHeckeRing`). This is a condition on counts of fixed points through their local terms.

The main result is that `h`-nullity is what a model of Kuga-Sato type (`TauCeti.KugaSatoModel`) at
a neat level sees of the holomorphic Lefschetz formula: if, on all deep levels `W_i`, the maps
`m_α ∘ p_q : W_i ⟶ Z` with the weights `b(q)` form a null family (`TauCeti.IsNullFamily`) of the
rank of `Z` in degree `h`, then `b` is `h`-null.

The proof counts the coincidences `(q, y)`: `b(q) ≠ 0` and `y ∈ W_i(ℂ)` with `p_1 y = m_{2α} p_q y`.
Write `y = [a]_i` for a moduli point `a = (x, J, P)`. Then `y` is a coincidence if and only if some
`z ∈ GL_n(E)` is an isomorphism `a (q, 2α) ≅ a`: `x⁻¹ z⁻¹ x ∈ q`, `φ₀(z)` commutes with `J`, and
every `P_j` solves `P ≡ 2 α_j z P` modulo the lattice `Λ = Eⁿ ∩ x Ôⁿ`. As `b` is regular, `z` has
separable characteristic polynomial and `J` is its marked reflection at exactly one index `μ`
(`Matrix.GeneralLinearGroup.exists_eq_markedReflection_of_commute`), and at a neat level `z` is
unique. The coincidence determines the marked triple `(x K(𝔑), z, μ)` up to `GL_n(E)`, and the
coincidences over one orbit are the points `[(x, J, P)]_i` moved by the deck group `Δ_i`, with `P`
running through the solutions modulo `Λ`. There are `#Δ_i · ∏_j [B_j⁻¹Λ : Λ]` of them, for
`B_j = 1 - 2 α_j z` (`TauCeti.CMType.card_solutionLattice_quotient`), and this product is the
value at `1` of the local term (`TauCeti.eval_one_localTerm_charpoly`), which is the
tangent polynomial at each of them. So the sum of the null family is `#Δ_i` times the sum of the
marked count terms.

## Main definitions

* `TauCeti.IsNullHecke`: `h`-null elements of the Hecke ring.
* `TauCeti.OccursInWeight`: systems of eigenvalues of the `τ_{w,j}` occurring in weight `h`.

## Main results

* `TauCeti.isNullHecke_zero`: `0` is `h`-null.
* `TauCeti.OccursInWeight.eq_zero_of_lt`: if `θ` occurs in weight `h`, then `θ(w, j) = 0` for
  `j > n`, as `τ_{w,j} = 0`.
* `TauCeti.KugaSatoModel.isNullHecke_of_isNullFamily`: the Lefschetz count over marked pairs.

## References

* M. F. Atiyah, R. Bott, *A Lefschetz fixed point formula for elliptic complexes. II.
  Applications*, Ann. of Math. 88 (1968), 451–491.
* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), chapter 7.

## Attribution

Adapted from `New.Variety.IsNullHecke`, `New.Variety.OccursInWeight` and
`New.Variety.Model.isNullHecke_of_isNullFamily` in
`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
commit 72fead102f663d5c7a407964a13dc0cf9d977207, file `grh/src/Lib/Shimura/Transfer/Lefschetz.lean`.
There the finiteness of the support is asked for every `α`; here once, as it does not depend on
`α`, and the combinations of words are the elements of the free algebra. The count is reorganised
around the isomorphisms `a (q, 2α) ≅ a` of the model.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory HeckeRing IsDedekindDomain Matrix NumberField Polynomial
open HeckeCosetModule (toFunction)
open RingHom (pointsAlong)
open scoped HeckeCosetModule NumberField.AdeleRing nonZeroDivisors

namespace TauCeti

section Definition

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] (Φ : CMType E) (φ₀ : Φ)
  {n : Type*} [Fintype n] [DecidableEq n] (ι : Type*) [Fintype ι] {𝔑 : Ideal (𝓞 E)}

/-- An element `b` of the Hecke ring of `(K(𝔑), GU⁺)` over `ℂ` is **`h`-null** (for marked
vectors indexed by `ι`) if, when `b` is regular, its marked count terms with weight `1` have finite
support and, for every `α ∈ 𝓞_Eᶥ`, its marked count terms with the weight
`ω(P, μ) = [X^h] p_{2α, P, μ}` add up to `0`. -/
def IsNullHecke (h : ℕ)
    (b : 𝕋 (unitarySimilitudesPlus E n) (similitudePrincipalLevel E n 𝔑) ℂ) : Prop :=
  IsRegularHecke b →
    (Function.support (countTerm Φ φ₀ (similitudePrincipalLevel E n 𝔑)
      (fun y μ ↦ GeneralLinearGroup.markedReflection y φ₀ μ) (toFunction b) 1)).Finite ∧
    ∀ α : ι → 𝓞 E, ∑ᶠ c, countTerm Φ φ₀ (similitudePrincipalLevel E n 𝔑)
      (fun y μ ↦ GeneralLinearGroup.markedReflection y φ₀ μ) (toFunction b)
      (fun P μ ↦ (localTerm Φ φ₀ (2 * α) P μ).coeff h) c = 0

variable {Φ φ₀ ι}

/-- Unfolding `TauCeti.IsNullHecke`. -/
theorem isNullHecke_iff {h : ℕ}
    {b : 𝕋 (unitarySimilitudesPlus E n) (similitudePrincipalLevel E n 𝔑) ℂ} :
    IsNullHecke Φ φ₀ ι h b ↔ (IsRegularHecke b →
      (Function.support (countTerm Φ φ₀ (similitudePrincipalLevel E n 𝔑)
        (fun y μ ↦ GeneralLinearGroup.markedReflection y φ₀ μ) (toFunction b) 1)).Finite ∧
      ∀ α : ι → 𝓞 E, ∑ᶠ c, countTerm Φ φ₀ (similitudePrincipalLevel E n 𝔑)
        (fun y μ ↦ GeneralLinearGroup.markedReflection y φ₀ μ) (toFunction b)
        (fun P μ ↦ (localTerm Φ φ₀ (2 * α) P μ).coeff h) c = 0) :=
  Iff.rfl

variable (Φ φ₀ ι) in
/-- The element `0` of the Hecke ring is `h`-null. -/
@[simp]
theorem isNullHecke_zero (h : ℕ) :
    IsNullHecke Φ φ₀ ι h
      (0 : 𝕋 (unitarySimilitudesPlus E n) (similitudePrincipalLevel E n 𝔑) ℂ) := by
  simp [isNullHecke_iff]

variable (Φ φ₀ ι) {K₀ : Type*} [Field K₀] [NumberField K₀] [IsCMField K₀] [Algebra K₀ E]
  [Algebra.IsQuadraticExtension ℚ K₀] (β₀ : 𝓞 K₀) (𝔑) (n : ℕ) in
/-- A system `θ(w, j)` of complex numbers, indexed by the safe places `w`
(`TauCeti.IsSafePlace β₀ 𝔑 w`) and `j ∈ ℕ`, **occurs in weight `h`** if for every element `p` of
the free algebra on the pairs `(w, j)`, that is every finite combination of words in the `(w, j)`,
whose value at `θ` is `1`, some `b p(τ)`, with `b` in the Hecke ring of `(K(𝔑), GU⁺)` for
`GL_n`, is not `h`-null. Here `p(τ)` is the value of `p` at the elements `τ_{w,j}` of the Hecke
ring (`TauCeti.tauHeckeRing`). -/
def OccursInWeight (θ : {w // IsSafePlace β₀ 𝔑 w} → ℕ → ℂ) (h : ℕ) : Prop :=
  ∀ p : FreeAlgebra ℂ ({w // IsSafePlace β₀ 𝔑 w} × ℕ),
    FreeAlgebra.lift ℂ (fun x ↦ θ x.1 x.2) p = 1 →
      ∃ b, ¬ IsNullHecke Φ φ₀ ι h
        (b * FreeAlgebra.lift ℂ (fun x ↦ tauHeckeRing K₀ 𝔑 ℂ n x.1.property.conjPlace_ne x.2) p)

/-- Unfolding `TauCeti.OccursInWeight`. -/
theorem occursInWeight_iff {K₀ : Type*} [Field K₀] [NumberField K₀] [IsCMField K₀] [Algebra K₀ E]
    [Algebra.IsQuadraticExtension ℚ K₀] {β₀ : 𝓞 K₀} {n : ℕ}
    {θ : {w // IsSafePlace β₀ 𝔑 w} → ℕ → ℂ} {h : ℕ} :
    OccursInWeight Φ φ₀ ι 𝔑 β₀ n θ h ↔ ∀ p : FreeAlgebra ℂ ({w // IsSafePlace β₀ 𝔑 w} × ℕ),
      FreeAlgebra.lift ℂ (fun x ↦ θ x.1 x.2) p = 1 →
        ∃ b, ¬ IsNullHecke Φ φ₀ ι h
          (b * FreeAlgebra.lift ℂ
            (fun x ↦ tauHeckeRing K₀ 𝔑 ℂ n x.1.property.conjPlace_ne x.2) p) :=
  Iff.rfl

/-- **A system occurring in weight `h` vanishes at `j > n`**: there `τ_{w,j} = 0`, so if
`θ(w, j) ≠ 0`, the multiple `p` of the word `(w, j)` with `p(θ) = 1` has `b p(τ) = 0` for every `b`,
which is `h`-null. -/
theorem OccursInWeight.eq_zero_of_lt {K₀ : Type*} [Field K₀] [NumberField K₀] [IsCMField K₀]
    [Algebra K₀ E] [Algebra.IsQuadraticExtension ℚ K₀] {β₀ : 𝓞 K₀} {n : ℕ}
    {θ : {w // IsSafePlace β₀ 𝔑 w} → ℕ → ℂ} {h : ℕ} (hθ : OccursInWeight Φ φ₀ ι 𝔑 β₀ n θ h)
    (w : {w // IsSafePlace β₀ 𝔑 w}) {j : ℕ} (hj : n < j) : θ w j = 0 := by
  by_contra hne
  obtain ⟨b, hb⟩ := occursInWeight_iff.1 hθ ((θ w j)⁻¹ • FreeAlgebra.ι ℂ (w, j)) (by simp [hne])
  exact hb (by simp [hj])

end Definition

/-- The multipliers `2α` in `E`. -/
private theorem coe_two_mul_apply {E ι : Type*} [Field E] (α : ι → 𝓞 E) (j : ι) :
    (((2 * α) j : 𝓞 E) : E) = 2 * (α j : E) := by
  rw [Pi.mul_apply, Pi.ofNat_apply, RingOfIntegers.coe_eq_algebraMap, map_mul, map_ofNat,
    ← RingOfIntegers.coe_eq_algebraMap]

/-! ### Fixed pairs -/

section FixedPair

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*} {𝔑 : Ideal (𝓞 E)}
  {b : 𝕋 (unitarySimilitudesPlus E n) (similitudePrincipalLevel E n 𝔑) ℂ}

/-- `b` is supported on `GU⁺`, as `K(𝔑) ⊆ GU⁺`. -/
private theorem mem_unitarySimilitudesPlus_of_toFunction_ne_zero {g : GL n 𝔸ᶠ[E]}
    (h : toFunction b g ≠ 0) : g ∈ unitarySimilitudesPlus E n :=
  HeckeCosetModule.mem_of_toFunction_ne_zero (similitudePrincipalLevel_le_unitarySimilitudesPlus 𝔑)
    (similitudePrincipalLevel_le_unitarySimilitudesPlus 𝔑) h

/-- If `b` does not vanish at `x⁻¹ z⁻¹ x`, then `x⁻¹ z x` is integral, as `b` is supported on
`GU⁺`. -/
private theorem integral_of_toFunction_ne_zero {x : GL n 𝔸ᶠ[E]} {z : GL n E}
    (h : toFunction b (x⁻¹ * (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z)⁻¹ * x) ≠ 0)
    (i j : n) :
    ((↑x⁻¹ : Matrix n n 𝔸ᶠ[E]) * (z : Matrix n n E).map (algebraMap E 𝔸ᶠ[E]) *
      (↑x : Matrix n n 𝔸ᶠ[E])) i j ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  have := (mem_unitarySimilitudesPlus_iff.1
    (mem_unitarySimilitudesPlus_of_toFunction_ne_zero h)).2 i j
  simpa [mul_assoc] using this

/-- If `x'⁻¹ w x ∈ K(𝔑)`, then `x'⁻¹ w x` is integral. -/
private theorem integral_of_mem_level {x x' : GL n 𝔸ᶠ[E]} {w : GL n E}
    (h : x'⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) w * x ∈
      similitudePrincipalLevel E n 𝔑) (i j : n) :
    ((↑x'⁻¹ : Matrix n n 𝔸ᶠ[E]) * (w : Matrix n n E).map (algebraMap E 𝔸ᶠ[E]) *
      (↑x : Matrix n n 𝔸ᶠ[E])) i j ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  simpa only [Units.val_mul, GeneralLinearGroup.val_map_apply] using
    (mem_similitudePrincipalLevel_iff_forall.1 h).2.1 i j

/-- If `b` is regular and does not vanish at `x⁻¹ z⁻¹ x`, then `z` has separable characteristic
polynomial. -/
private theorem separable_of_toFunction_ne_zero (hb : IsRegularHecke b) {x : GL n 𝔸ᶠ[E]}
    {z : GL n E}
    (h : toFunction b (x⁻¹ * (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z)⁻¹ * x) ≠ 0) :
    (z : Matrix n n E).charpoly.Separable := by
  obtain ⟨D, hD, hx⟩ := HeckeCosetModule.exists_mem_toSet_of_toFunction_ne_zero h
  exact isRegularHecke_iff.1 hb hD hx

variable (b) in
/-- A **fixed pair** `(z, μ)` of a moduli point `a = (x, J, P)` for `b` and multipliers `2α`:
`b(x⁻¹ z⁻¹ x) ≠ 0`, `J` is the marked reflection of `z` at `μ`, and every `P_j` solves
`P ≡ 2 α_j z P` modulo the lattice of `x`. -/
private structure IsFixedPair (α : ι → 𝓞 E) (a : ModuliPoint Φ φ₀ n ι) (z : GL n E) (μ : n) :
    Prop where
  ne_zero : toFunction b
    (a.frame⁻¹ * (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z)⁻¹ * a.frame) ≠ 0
  reflection_eq : a.reflection = GeneralLinearGroup.markedReflection z φ₀ μ
  mem_solutionLattice (j : ι) :
    a.markedPoint j ∈ Φ.solutionLattice a.frame (z : Matrix n n E) (α j)

/-- **Fixed points of the action as fixed pairs.** For `g ∈ GU⁺`, `z` is an isomorphism
`a (g, 2α) ≅ a` at level `K(𝔑)` if and only if `x⁻¹ z⁻¹ x ∈ g K(𝔑)`, `z` fixes `J`, and every
`P_j` solves `P ≡ 2 α_j z P` modulo the lattice of `x`. -/
private theorem isLevelIso_act_iff (g : unitarySimilitudesPlus E n) (α : ι → 𝓞 E)
    (a : ModuliPoint Φ φ₀ n ι) (z : GL n E) :
    ModuliPoint.IsLevelIso (similitudePrincipalLevel E n 𝔑) z (a.act g (2 * α)) a ↔
      ((a.frame⁻¹ * (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z)⁻¹ * a.frame :
        GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑) = (g : GL n 𝔸ᶠ[E]) ∧
      ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) z) • a.reflection =
        a.reflection ∧
      ∀ j, a.markedPoint j ∈ Φ.solutionLattice a.frame (z : Matrix n n E) (α j) := by
  rw [ModuliPoint.isLevelIso_iff, QuotientGroup.eq, ModuliPoint.act_reflection,
    ModuliPoint.act_frame]
  refine and_congr (by simp [mul_assoc]) (and_congr Iff.rfl (forall_congr' fun j ↦ ?_))
  have hz : (z : Matrix n n E) * scalar n ((2 * α) j : E) =
      (2 * (α j : E)) • (z : Matrix n n E) := by
    rw [coe_two_mul_apply]
    simp [smul_eq_mul_diagonal]
  -- `z (2 α_j P) - P = -(1 - 2 α_j z) P`
  rw [CMType.mem_solutionLattice_iff, ← neg_mem_iff, ModuliPoint.act_markedPoint,
    ← CMType.matrixAction_mul_apply, hz]
  simp [CMType.matrixAction_sub]

/-- For a fixed pair `(z, μ)`, `z` fixes `J` under conjugation: it commutes with its marked
reflections. -/
private theorem IsFixedPair.smul_reflection {α : ι → 𝓞 E} {a : ModuliPoint Φ φ₀ n ι} {z : GL n E}
    {μ : n} (h : IsFixedPair b α a z μ) :
    ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) z) • a.reflection = a.reflection :=
  (ConjAct.units_smul_eq_self_iff _ _).2
    (h.reflection_eq ▸ GeneralLinearGroup.commute_markedReflection z φ₀ μ)

/-- A fixed pair whose coset is `g K(𝔑)` is an isomorphism `a (g, 2α) ≅ a`. -/
private theorem IsFixedPair.isLevelIso {α : ι → 𝓞 E} {a : ModuliPoint Φ φ₀ n ι} {z : GL n E}
    {μ : n} (h : IsFixedPair b α a z μ) (g : unitarySimilitudesPlus E n)
    (hg : ((a.frame⁻¹ * (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z)⁻¹ * a.frame :
      GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑) = (g : GL n 𝔸ᶠ[E])) :
    ModuliPoint.IsLevelIso (similitudePrincipalLevel E n 𝔑) z (a.act g (2 * α)) a :=
  (isLevelIso_act_iff g α a z).2 ⟨hg, h.smul_reflection, h.mem_solutionLattice⟩

/-- An isomorphism `a (g, 2α) ≅ a` with `b(g) ≠ 0`, for regular `b`, is a fixed pair, with the mark
given by the reflection of `a`. -/
private theorem exists_isFixedPair (hb : IsRegularHecke b) {g : unitarySimilitudesPlus E n}
    (hg : toFunction b g ≠ 0) {α : ι → 𝓞 E} {a : ModuliPoint Φ φ₀ n ι} {z : GL n E}
    (hz : ModuliPoint.IsLevelIso (similitudePrincipalLevel E n 𝔑) z (a.act g (2 * α)) a) :
    ∃ μ, IsFixedPair b α a z μ ∧
      ((a.frame⁻¹ * (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z)⁻¹ * a.frame :
        GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑) = (g : GL n 𝔸ᶠ[E]) := by
  obtain ⟨hq, hJ, hP⟩ := (isLevelIso_act_iff g α a z).1 hz
  have hne : toFunction b
      (a.frame⁻¹ * (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z)⁻¹ * a.frame) ≠ 0 := by
    rwa [HeckeCosetModule.toFunction_eq_of_mk_eq b hq]
  obtain ⟨μ, -, hμ⟩ := GeneralLinearGroup.exists_eq_markedReflection_of_commute
    ((separable_of_toFunction_ne_zero hb hne).map (f := (φ₀ : E →+* ℂ))) a.isNegReflection
    ((ConjAct.units_smul_eq_self_iff _ _).1 hJ)
  exact ⟨μ, ⟨hne, (hμ μ).2 rfl, hP⟩, hq⟩

/-- **Isomorphisms carry fixed pairs to fixed pairs**: if `w` is an isomorphism `a ≅ a'` at level
`K(𝔑)` and `(z, μ)` is a fixed pair of `a`, then `(w z w⁻¹, μ)` is a fixed pair of `a'`. -/
private theorem IsFixedPair.conj {α : ι → 𝓞 E} {a a' : ModuliPoint Φ φ₀ n ι} {w z : GL n E}
    {μ : n} (hw : ModuliPoint.IsLevelIso (similitudePrincipalLevel E n 𝔑) w a a')
    (h : IsFixedPair b α a z μ) : IsFixedPair b α a' (w * z * w⁻¹) μ := by
  set ι₀ := GeneralLinearGroup.map (n := n) (algebraMap E 𝔸ᶠ[E])
  have hk := hw.mem_level
  have hne : toFunction b (a'.frame⁻¹ * (ι₀ (w * z * w⁻¹))⁻¹ * a'.frame) ≠ 0 := by
    have e : a'.frame⁻¹ * (ι₀ (w * z * w⁻¹))⁻¹ * a'.frame =
        (a'.frame⁻¹ * ι₀ w * a.frame) * (a.frame⁻¹ * (ι₀ z)⁻¹ * a.frame) *
          (a'.frame⁻¹ * ι₀ w * a.frame)⁻¹ := by
      simp only [map_mul, map_inv]
      group
    rw [e, HeckeCosetModule.toFunction_mul_mul b hk (inv_mem hk)]
    exact h.ne_zero
  refine ⟨hne, ?_, fun j ↦ ?_⟩
  · rw [← hw.reflection_eq, h.reflection_eq, GeneralLinearGroup.markedReflection_conj]
  · -- `P'_j = w P_j - (w P_j - P'_j)`
    have h₁ := CMType.matrixAction_mem_solutionLattice (integral_of_mem_level hk)
      (h.mem_solutionLattice j)
    rw [← Units.val_mul, ← Units.val_mul] at h₁
    have h₂ := CMType.map_frameLattice_le_solutionLattice (integral_of_toFunction_ne_zero hne) Φ
      (α j) (hw.sub_mem j)
    simpa using sub_mem h₁ h₂

/-- **Uniqueness of fixed pairs** at a neat level, for regular `b`: two fixed pairs of a moduli
point with the same coset of `K(𝔑)` are equal. -/
private theorem IsFixedPair.unique (h𝔑 : IsNeatLevel Φ φ₀ n 𝔑) (hb : IsRegularHecke b)
    {α : ι → 𝓞 E} {a : ModuliPoint Φ φ₀ n ι} {z z' : GL n E} {μ μ' : n}
    (h : IsFixedPair b α a z μ) (h' : IsFixedPair b α a z' μ')
    (hzz' : ((a.frame⁻¹ * (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z)⁻¹ * a.frame :
      GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑) =
        (a.frame⁻¹ * (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z')⁻¹ * a.frame :
          GL n 𝔸ᶠ[E])) : z = z' ∧ μ = μ' := by
  -- `z z'⁻¹` is an automorphism of the signed frame `(x, J)` at level `K(𝔑)`
  obtain rfl : z = z' := by
    refine mul_inv_eq_one.1 ((isNeatLevel_iff.1 h𝔑).2 a.isSignedFrame ?_ ?_)
    · simpa [mul_assoc] using QuotientGroup.eq.1 hzz'
    · rw [map_mul, map_inv, map_mul, map_inv, mul_smul,
        inv_smul_eq_iff.2 h'.smul_reflection.symm, h.smul_reflection]
  obtain ⟨i, -, hi⟩ := GeneralLinearGroup.exists_eq_markedReflection_of_commute
    ((separable_of_toFunction_ne_zero hb h.ne_zero).map (f := (φ₀ : E →+* ℂ)))
    a.isNegReflection (h.reflection_eq ▸ GeneralLinearGroup.commute_markedReflection z φ₀ μ)
  exact ⟨rfl, ((hi μ).1 h.reflection_eq).symm.trans ((hi μ').1 h'.reflection_eq)⟩

variable (𝔑) in
/-- The orbit under `GL_n(E)` of the marked triple `(x K(𝔑), z, μ)`. -/
private abbrev markedOrbit (x : GL n 𝔸ᶠ[E]) (z : GL n E) (μ : n) :
    MulAction.orbitRel.Quotient (GL n E)
      (MarkedTriple n E (GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑) n) :=
  ⟦⟨(x : GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑), z, μ⟩⟧

/-- Two marked triples `(x K(𝔑), z, μ)` and `(x' K(𝔑), z', μ')` lie in the same orbit of `GL_n(E)`
if and only if some `w` has `x⁻¹ w x' ∈ K(𝔑)`, `w z' w⁻¹ = z` and `μ' = μ`. -/
private theorem mk_eq_mk_iff {x x' : GL n 𝔸ᶠ[E]} {z z' : GL n E} {μ μ' : n} :
    markedOrbit 𝔑 x z μ = markedOrbit 𝔑 x' z' μ' ↔
      ∃ w : GL n E, x⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) w * x' ∈
        similitudePrincipalLevel E n 𝔑 ∧ w * z' * w⁻¹ = z ∧ μ' = μ := by
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  refine exists_congr fun w ↦ ?_
  rw [MarkedTriple.ext_iff, MarkedTriple.smul_pt, MarkedTriple.smul_elt, MarkedTriple.smul_mark,
    MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq, ← inv_mem_iff]
  simp [mul_assoc]

variable (b) in
open Classical in
/-- The marked count term of `b` at the orbit of `(x K(𝔑), z, μ)`: `TauCeti.countTerm_mk` for the
marked reflection and the function of `b`. -/
private theorem countTerm_markedOrbit (ω : E[X] → n → ℂ) (x : GL n 𝔸ᶠ[E]) (z : GL n E) (μ : n) :
    countTerm Φ φ₀ (similitudePrincipalLevel E n 𝔑)
      (fun y μ ↦ GeneralLinearGroup.markedReflection y φ₀ μ) (toFunction b) ω
        (markedOrbit 𝔑 x z μ) =
      if IsSignedFrame Φ φ₀ x (GeneralLinearGroup.markedReflection z φ₀ μ) then
        toFunction b (x⁻¹ * (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z)⁻¹ * x) *
          ω (z : Matrix n n E).charpoly μ
      else 0 :=
  countTerm_mk (similitudePrincipalLevel_le 𝔑)
    (fun z y μ ↦ GeneralLinearGroup.markedReflection_conj z y φ₀ μ)
    (fun _ hk g ↦ HeckeCosetModule.toFunction_mul_mul b (inv_mem hk) hk g) ω x z μ

variable (Φ) in
/-- The solutions `P` of `P ≡ 2 β z P` modulo the lattice `Eⁿ ∩ x Ôⁿ`, as a quotient by it. -/
private abbrev SolutionQuotient (x : GL n 𝔸ᶠ[E]) (z : GL n E) (β : 𝓞 E) : Type _ :=
  Φ.solutionLattice x z β ⧸
    (x.frameLattice.toAddSubgroup.map Φ.vecEmbedding).addSubgroupOf (Φ.solutionLattice x z β)

end FixedPair

/-! ### The count -/

namespace KugaSatoModel

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*} [Fintype ι]
  {K₀ : Type*} [Field K₀] [NumberField K₀] [IsCMField K₀] [Algebra K₀ E] {β₀ : 𝓞 K₀}
  {𝔑 : Ideal (𝓞 E)} {R : Subalgebra (𝓞 E) E} (T : KugaSatoModel Φ φ₀ n ι β₀ 𝔑 R)
  {b : 𝕋 (unitarySimilitudesPlus E n) (similitudePrincipalLevel E n 𝔑) ℂ}

/-- At a neat level, the points of `W_i` obtained from a moduli point `a` by replacing its vectors
with representatives of classes of `P_j` modulo the lattice of `a` and moving by the deck group are
distinct. -/
private theorem injective_app_deck_point (h𝔑 : IsNeatLevel Φ φ₀ n 𝔑)
    (i : Finset ((𝓞 E)⁰ × unitarySimilitudesPlus E n)) (a : ModuliPoint Φ φ₀ n ι)
    (L : ι → AddSubgroup (Φ → n → ℂ)) :
    Function.Injective fun u : (∀ j, L j ⧸
        (a.frame.frameLattice.toAddSubgroup.map Φ.vecEmbedding).addSubgroupOf (L j)) ×
        T.deckGroup i ↦
      ((pointsAlong ((φ₀ : E →+* ℂ).comp (algebraMap R E))).map (T.deck i u.2).asIso.hom).app _
        (T.point i {a with markedPoint := fun j ↦ ((u.1 j).out : Φ → n → ℂ)}) := by
  rintro ⟨u, δ⟩ ⟨v, ε⟩ e
  dsimp only at e
  have h₁ := (T.app_leg_one_app_deck i δ _).symm.trans
    ((congrArg _ e).trans (T.app_leg_one_app_deck i ε _))
  -- the two moduli points are isomorphic, through `1` by neatness
  obtain ⟨w, hw⟩ := (T.app_leg_one_point_eq_iff i _ _).1 h₁
  obtain rfl : w = 1 := (isNeatLevel_iff.1 h𝔑).2 a.isSignedFrame hw.mem_level hw.reflection_eq
  obtain rfl : u = v := funext fun j ↦ by
    have := hw.sub_mem j
    rw [Units.val_one, CMType.matrixAction_one, LinearMap.id_apply] at this
    rw [← QuotientAddGroup.out_eq' (u j), ← QuotientAddGroup.out_eq' (v j), QuotientAddGroup.eq,
      AddSubgroup.mem_addSubgroupOf]
    simpa [neg_add_eq_sub] using neg_mem this
  -- the deck group acts freely
  obtain ⟨δ', -, hδ'⟩ := T.existsUnique_app_deck_eq (T.app_leg_one_app_deck i δ
    (T.point i {a with markedPoint := fun j ↦ ((u j).out : Φ → n → ℂ)})).symm
  exact Prod.ext rfl ((hδ' δ rfl).trans (hδ' ε e.symm).symm)

variable (b) in
/-- The **coincidences** of the null family on level `i` with multipliers `2α`: the pairs `(q, y)`
of a coset `q` with `b(q) ≠ 0` and a complex point `y` of `W_i` with `p_1 y = m_{2α} (p_q y)`. -/
private def coincidences (i : Finset ((𝓞 E)⁰ × unitarySimilitudesPlus E n)) (α : ι → 𝓞 E) :
    Set ((GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑) ×
      ((pointsAlong ((φ₀ : E →+* ℂ).comp (algebraMap R E))).obj (T.cover i)).obj (.of ℂ ℂ)) :=
  {s | toFunction b s.1.out ≠ 0 ∧
    ((pointsAlong ((φ₀ : E →+* ℂ).comp (algebraMap R E))).map
      (T.leg i ((1 : GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑))).app _ s.2 =
      ((pointsAlong ((φ₀ : E →+* ℂ).comp (algebraMap R E))).map
        (T.leg i s.1 ≫ T.mulMap (2 * α))).app _ s.2}

/-- Unfolding `coincidences`: the set of coincidences in `TauCeti.isNullFamily_iff` for the maps
`m_{2α} ∘ p_q` with weights `b(q)` and `c = p_1`. -/
private theorem coincidences_eq (i : Finset ((𝓞 E)⁰ × unitarySimilitudesPlus E n)) (α : ι → 𝓞 E) :
    T.coincidences b i α = {s | toFunction b s.1.out ≠ 0 ∧
      ((pointsAlong ((φ₀ : E →+* ℂ).comp (algebraMap R E))).map
        (T.leg i ((1 : GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑))).app _ s.2 =
        ((pointsAlong ((φ₀ : E →+* ℂ).comp (algebraMap R E))).map
          (T.leg i s.1 ≫ T.mulMap (2 * α))).app _ s.2} :=
  rfl

/-- For `g ∈ GU⁺` with `b(g) ≠ 0` and `g K(𝔑) ∈ s_i`, the point `[a]_i` is a coincidence at `g K(𝔑)`
exactly when `a` has a fixed pair with coset `g K(𝔑)`. -/
private theorem app_leg_eq_iff_exists_isFixedPair (hb : IsRegularHecke b)
    {g : unitarySimilitudesPlus E n} (hg : toFunction b g ≠ 0)
    {i : Finset ((𝓞 E)⁰ × unitarySimilitudesPlus E n)}
    (hgi : ((g : GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑) ∈ T.legIndices i)
    (α : ι → 𝓞 E) (a : ModuliPoint Φ φ₀ n ι) :
    ((pointsAlong ((φ₀ : E →+* ℂ).comp (algebraMap R E))).map
      (T.leg i ((1 : GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ _))).app _ (T.point i a) =
      ((pointsAlong ((φ₀ : E →+* ℂ).comp (algebraMap R E))).map
        (T.leg i ((g : GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ _) ≫ T.mulMap (2 * α))).app _ (T.point i a) ↔
    ∃ z μ, IsFixedPair b α a z μ ∧
      ((a.frame⁻¹ * (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z)⁻¹ * a.frame :
        GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑) = (g : GL n 𝔸ᶠ[E]) := by
  rw [T.app_leg_comp_mulMap_point i g hgi, eq_comm, T.app_leg_one_point_eq_iff]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨μ, hf, hc⟩ := exists_isFixedPair hb hg hz
    exact ⟨z, μ, hf, hc⟩
  · rintro ⟨z, μ, hf, hc⟩
    exact ⟨z, hf.isLevelIso g hc⟩

/-- A coset `q` with `b(q) ≠ 0` is `g K(𝔑)` for some `g ∈ GU⁺` with `b(g) ≠ 0`. -/
private theorem exists_eq_mk_of_toFunction_ne_zero
    {q : GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑} (hq : toFunction b q.out ≠ 0) :
    ∃ g : unitarySimilitudesPlus E n, toFunction b g ≠ 0 ∧ ((g : GL n 𝔸ᶠ[E]) : _ ⧸ _) = q :=
  ⟨⟨q.out, mem_unitarySimilitudesPlus_of_toFunction_ne_zero hq⟩, hq, QuotientGroup.out_eq' q⟩

/-- **Coincidences are fixed pairs**: on a level `i` containing the cosets where `b` does not
vanish, with lifts `[a_y]_i = y` of the complex points, `(q, y)` is a coincidence exactly when
`a_y` has a fixed pair with coset `q`. -/
private theorem mem_coincidences_iff (hb : IsRegularHecke b)
    {i : Finset ((𝓞 E)⁰ × unitarySimilitudesPlus E n)}
    (hleg : ∀ q : GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑, toFunction b q.out ≠ 0 →
      q ∈ T.legIndices i)
    {lift : ((pointsAlong ((φ₀ : E →+* ℂ).comp (algebraMap R E))).obj (T.cover i)).obj
      (.of ℂ ℂ) → ModuliPoint Φ φ₀ n ι} (hlift : ∀ y, T.point i (lift y) = y)
    {α : ι → 𝓞 E} {s} :
    s ∈ T.coincidences b i α ↔ ∃ z μ, IsFixedPair b α (lift s.2) z μ ∧
      (((lift s.2).frame⁻¹ * (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z)⁻¹ *
        (lift s.2).frame : GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑) = s.1 := by
  obtain ⟨q, y⟩ := s
  constructor
  · rintro ⟨hq, hy⟩
    obtain ⟨g, hg, rfl⟩ := exists_eq_mk_of_toFunction_ne_zero hq
    rw [← hlift y] at hy
    exact (T.app_leg_eq_iff_exists_isFixedPair hb hg (hleg _ hq) α _).1 hy
  · rintro ⟨z, μ, hf, hc⟩
    have hq : toFunction b q.out ≠ 0 := by
      rw [← HeckeCosetModule.toFunction_eq_of_mk_eq b (hc.trans (QuotientGroup.out_eq' q).symm)]
      exact hf.ne_zero
    obtain ⟨g, hg, rfl⟩ := exists_eq_mk_of_toFunction_ne_zero hq
    refine ⟨hq, ?_⟩
    dsimp only
    rw [← hlift y]
    exact (T.app_leg_eq_iff_exists_isFixedPair hb hg (hleg _ hq) α _).2 ⟨z, μ, hf, hc⟩

variable (b) in
/-- `(z_s, μ_s)` is, for every coincidence `s`, a fixed pair of `a_{s.2}` with coset `s.1`. -/
private def IsPairChoice (i : Finset ((𝓞 E)⁰ × unitarySimilitudesPlus E n)) (α : ι → 𝓞 E)
    (lift : ((pointsAlong ((φ₀ : E →+* ℂ).comp (algebraMap R E))).obj (T.cover i)).obj
      (.of ℂ ℂ) → ModuliPoint Φ φ₀ n ι)
    (zf : (GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑) ×
      ((pointsAlong ((φ₀ : E →+* ℂ).comp (algebraMap R E))).obj (T.cover i)).obj (.of ℂ ℂ) →
        GL n E)
    (μf : (GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑) ×
      ((pointsAlong ((φ₀ : E →+* ℂ).comp (algebraMap R E))).obj (T.cover i)).obj (.of ℂ ℂ) → n) :
    Prop :=
  ∀ s ∈ T.coincidences b i α, IsFixedPair b α (lift s.2) (zf s) (μf s) ∧
    (((lift s.2).frame⁻¹ * (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (zf s))⁻¹ *
      (lift s.2).frame : GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑) = s.1

section Count

/-! Throughout, `i` is a level containing the cosets where `b` does not vanish, `y ↦ a_y` lifts the
complex points of `W_i` to moduli points, and `(z_s, μ_s)` is a fixed pair of `a_{s.2}` with coset
`s.1` for each coincidence `s`. -/

variable {i : Finset ((𝓞 E)⁰ × unitarySimilitudesPlus E n)} {α : ι → 𝓞 E}
  {lift : ((pointsAlong ((φ₀ : E →+* ℂ).comp (algebraMap R E))).obj (T.cover i)).obj
    (.of ℂ ℂ) → ModuliPoint Φ φ₀ n ι}
  {zf : (GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑) ×
    ((pointsAlong ((φ₀ : E →+* ℂ).comp (algebraMap R E))).obj (T.cover i)).obj (.of ℂ ℂ) →
      GL n E}
  {μf : (GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑) ×
    ((pointsAlong ((φ₀ : E →+* ℂ).comp (algebraMap R E))).obj (T.cover i)).obj (.of ℂ ℂ) → n}
  (h𝔑 : IsNeatLevel Φ φ₀ n 𝔑) (hb : IsRegularHecke b)
  (hleg : ∀ q : GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑, toFunction b q.out ≠ 0 →
    q ∈ T.legIndices i)
  (hlift : ∀ y, T.point i (lift y) = y)
include h𝔑 hb hleg hlift

/-- **Fixed pairs give coincidences**: if `a` has a fixed pair `(z, μ)` and `p_1 y = p_1 [a]_i`,
then `y` is the point of a coincidence whose marked triple lies in the orbit of
`(x K(𝔑), z, μ)`. -/
private theorem exists_mem_coincidences (hzμ : T.IsPairChoice b i α lift zf μf)
    {a : ModuliPoint Φ φ₀ n ι} {z : GL n E} {μ : n}
    (h : IsFixedPair b α a z μ)
    {y : ((pointsAlong ((φ₀ : E →+* ℂ).comp (algebraMap R E))).obj (T.cover i)).obj (.of ℂ ℂ)}
    (hy : ((pointsAlong ((φ₀ : E →+* ℂ).comp (algebraMap R E))).map
      (T.leg i ((1 : GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ _))).app _ y =
      ((pointsAlong ((φ₀ : E →+* ℂ).comp (algebraMap R E))).map
        (T.leg i ((1 : GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ _))).app _ (T.point i a)) :
    ∃ s ∈ T.coincidences b i α, s.2 = y ∧
      markedOrbit 𝔑 (lift s.2).frame (zf s) (μf s) = markedOrbit 𝔑 a.frame z μ := by
  obtain ⟨w, hw⟩ := (T.app_leg_one_point_eq_iff i a (lift y)).1 (by rw [hlift]; exact hy.symm)
  have hf := h.conj hw
  have hs : ((((lift y).frame⁻¹ * (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (w * z * w⁻¹))⁻¹ *
      (lift y).frame : GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑), y) ∈
        T.coincidences b i α :=
    (T.mem_coincidences_iff hb hleg hlift).2 ⟨_, μ, hf, rfl⟩
  obtain ⟨hf', hc'⟩ := hzμ _ hs
  obtain ⟨hz, hμ⟩ := hf'.unique h𝔑 hb hf hc'
  refine ⟨_, hs, rfl, ?_⟩
  rw [hz, hμ, mk_eq_mk_iff]
  exact ⟨w, hw.mem_level, rfl, rfl⟩

omit h𝔑 hb hleg in
/-- A coincidence `s` in the orbit of the coincidence `t` has as point some `[a_P]_i` moved by the
deck group, where `a_P` is `a_{t.2}` with vectors `P_j` running through representatives of the
solutions modulo the lattice. -/
private theorem mem_range_of_mk_eq (hzμ : T.IsPairChoice b i α lift zf μf) {t s}
    (ht : t ∈ T.coincidences b i α)
    (hs : s ∈ T.coincidences b i α)
    (hψ : markedOrbit 𝔑 (lift s.2).frame (zf s) (μf s) =
      markedOrbit 𝔑 (lift t.2).frame (zf t) (μf t)) :
    s.2 ∈ Set.range fun u : (∀ j, SolutionQuotient Φ (lift t.2).frame (zf t) (α j)) ×
        T.deckGroup i ↦
      ((pointsAlong ((φ₀ : E →+* ℂ).comp (algebraMap R E))).map (T.deck i u.2).asIso.hom).app _
        (T.point i {lift t.2 with markedPoint := fun j ↦ ((u.1 j).out : Φ → n → ℂ)}) := by
  obtain ⟨hft, -⟩ := hzμ t ht
  obtain ⟨hfs, -⟩ := hzμ s hs
  obtain ⟨w, hw, hwz, hwμ⟩ := mk_eq_mk_iff.1 hψ.symm
  -- `w` carries `a_{s.2}` to `a_{t.2}` with the vectors `w P_j`, which are solutions for `z_t`
  set a'' : ModuliPoint Φ φ₀ n ι :=
    {lift t.2 with markedPoint := fun j ↦ Φ.matrixAction w ((lift s.2).markedPoint j)} with ha''
  have hiso : ModuliPoint.IsLevelIso (similitudePrincipalLevel E n 𝔑) w (lift s.2) a'' := by
    refine ⟨hw, ?_, fun j ↦ ?_⟩
    · rw [hfs.reflection_eq, ← GeneralLinearGroup.markedReflection_conj, hwz, hwμ]
      exact hft.reflection_eq.symm
    · simp only [ha'', sub_self]
      exact zero_mem _
  have hP (j : ι) : a''.markedPoint j ∈
      Φ.solutionLattice (lift t.2).frame (zf t : Matrix n n E) (α j) := by
    simpa only [hwz] using (hfs.conj hiso).mem_solutionLattice j
  -- replace the vectors by the chosen representatives of their classes
  set u : ∀ j, SolutionQuotient Φ (lift t.2).frame (zf t) (α j) :=
    fun j ↦ (⟨a''.markedPoint j, hP j⟩ :
      Φ.solutionLattice (lift t.2).frame (zf t : Matrix n n E) (α j))
  have hiso₁ : ModuliPoint.IsLevelIso (similitudePrincipalLevel E n 𝔑) 1 a''
      {lift t.2 with markedPoint := fun j ↦ ((u j).out : Φ → n → ℂ)} := by
    refine ⟨by simp [a''], by simp [a''], fun j ↦ ?_⟩
    have := AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' (u j)))
    rw [Units.val_one, CMType.matrixAction_one, LinearMap.id_apply]
    simpa [neg_add_eq_sub] using this
  have h₁ := (T.app_leg_one_point_eq_iff i _ _).2 ⟨w, hiso⟩
  have h₂ := (T.app_leg_one_point_eq_iff i _ _).2 ⟨1, hiso₁⟩
  rw [hlift] at h₁
  obtain ⟨δ, hδ, -⟩ := T.existsUnique_app_deck_eq (h₂.symm.trans h₁.symm)
  exact ⟨(u, δ), hδ⟩

omit hb hleg hlift in
/-- At a neat level, two coincidences with the same point and the same orbit are equal. -/
private theorem eq_of_mk_eq (hzμ : T.IsPairChoice b i α lift zf μf) {s s'}
    (hs : s ∈ T.coincidences b i α)
    (hs' : s' ∈ T.coincidences b i α)
    (hψ : markedOrbit 𝔑 (lift s.2).frame (zf s) (μf s) =
      markedOrbit 𝔑 (lift s'.2).frame (zf s') (μf s'))
    (hss' : s.2 = s'.2) : s = s' := by
  obtain ⟨hfs, hcs⟩ := hzμ s hs
  obtain ⟨hfs', hcs'⟩ := hzμ s' hs'
  obtain ⟨w, hw, hwz, hwμ⟩ := mk_eq_mk_iff.1 hψ
  rw [hss'] at hw hfs hcs
  -- `w` is an automorphism of the signed frame of `a_{s.2}`, so `w = 1`
  obtain rfl : w = 1 := (isNeatLevel_iff.1 h𝔑).2 (lift s'.2).isSignedFrame hw (by
    conv_lhs => rw [hfs'.reflection_eq]
    rw [← GeneralLinearGroup.markedReflection_conj, hwz, hwμ, ← hfs.reflection_eq])
  have hz : zf s' = zf s := by simpa using hwz
  exact Prod.ext (hcs.symm.trans (by rw [← hz]; exact hcs')) hss'

/-- **The fibres of the coincidences over the orbits of marked triples**: for a coincidence `t`,
the coincidences with the orbit of `t` correspond, through their points, to the points
`[a_P]_i` moved by the deck group, where `a_P` is `a_{t.2}` with vectors `P_j` running through
representatives of the solutions modulo the lattice. -/
private theorem card_fibre (hzμ : T.IsPairChoice b i α lift zf μf) {t}
    (ht : t ∈ T.coincidences b i α) :
    Nat.card {s ∈ T.coincidences b i α |
      markedOrbit 𝔑 (lift s.2).frame (zf s) (μf s) =
        markedOrbit 𝔑 (lift t.2).frame (zf t) (μf t)} =
      (∏ j, Nat.card (SolutionQuotient Φ (lift t.2).frame (zf t) (α j))) *
        Nat.card (T.deckGroup i) := by
  obtain ⟨hft, -⟩ := hzμ t ht
  rw [← Nat.card_pi, ← Nat.card_prod, ← Nat.card_range_of_injective
    (T.injective_app_deck_point h𝔑 i (lift t.2) fun j ↦
      Φ.solutionLattice (lift t.2).frame (zf t : Matrix n n E) (α j))]
  refine Nat.card_congr (Set.BijOn.equiv (fun s ↦ s.2) ⟨?_, ?_, ?_⟩)
  · rintro s ⟨hs, hψ⟩
    exact T.mem_range_of_mk_eq hlift hzμ ht hs hψ
  · rintro s ⟨hs, hψ⟩ s' ⟨hs', hψ'⟩ (hss' : s.2 = s'.2)
    exact T.eq_of_mk_eq h𝔑 hzμ hs hs' (hψ.trans hψ'.symm) hss'
  · rintro y ⟨⟨u, δ⟩, rfl⟩
    obtain ⟨s, hs, hs2, hψ⟩ := T.exists_mem_coincidences h𝔑 hb hleg hlift hzμ
      (a := {lift t.2 with markedPoint := fun j ↦ ((u j).out : Φ → n → ℂ)})
      ⟨hft.ne_zero, hft.reflection_eq, fun j ↦ (u j).out.property⟩ (T.app_leg_one_app_deck i δ _)
    exact ⟨s, ⟨hs, hψ⟩, hs2⟩

/-- **Every orbit with a nonzero count term is the orbit of a coincidence**: for a marked triple
`(x K(𝔑), z, μ)` with nonzero term, `(z, μ)` is a fixed pair of the moduli point
`(x, ℓ(z, μ), 0)`. -/
private theorem mem_image_of_countTerm_ne_zero (hzμ : T.IsPairChoice b i α lift zf μf)
    {ω : E[X] → n → ℂ} {c : MulAction.orbitRel.Quotient (GL n E)
      (MarkedTriple n E (GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑) n)}
    (hc : countTerm Φ φ₀ (similitudePrincipalLevel E n 𝔑)
      (fun y μ ↦ GeneralLinearGroup.markedReflection y φ₀ μ) (toFunction b) ω c ≠ 0) :
    c ∈ (fun s ↦ markedOrbit 𝔑 (lift s.2).frame (zf s) (μf s)) '' T.coincidences b i α := by
  classical
  obtain ⟨⟨q, y, μ⟩, rfl⟩ := Quotient.exists_rep c
  rw [← QuotientGroup.out_eq' q, countTerm_markedOrbit] at hc
  obtain ⟨hsig, hne⟩ := ite_ne_right_iff.1 hc
  have hne' := left_ne_zero_of_mul hne
  obtain ⟨s, hs, -, hψ⟩ := T.exists_mem_coincidences h𝔑 hb hleg hlift hzμ
    (a := ⟨q.out, _, 0, hsig, GeneralLinearGroup.isNegReflection_markedReflection
      ((separable_of_toFunction_ne_zero hb hne').map (f := (φ₀ : E →+* ℂ))) μ⟩)
    ⟨hne', rfl, fun j ↦ zero_mem _⟩ rfl
  exact ⟨s, hs, hψ.trans (congrArg (fun p ↦ (⟦⟨p, y, μ⟩⟧ : MulAction.orbitRel.Quotient (GL n E)
    (MarkedTriple n E (GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑) n)))
      (QuotientGroup.out_eq' q))⟩

omit h𝔑 in
/-- At a coincidence `s`, the local term of its fixed pair is a tangent polynomial of `p_1` and
`m_{2α} ∘ p_{s.1}` at `s.2`, with nonzero value at `1`. -/
private theorem isTangentPoly_localTerm (hzμ : T.IsPairChoice b i α lift zf μf) {s}
    (hs : s ∈ T.coincidences b i α) :
    FunctorOfPoints.IsTangentPoly T.dimension
      ((pointsAlong ((φ₀ : E →+* ℂ).comp (algebraMap R E))).map
        (T.leg i ((1 : GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ _)))
      ((pointsAlong ((φ₀ : E →+* ℂ).comp (algebraMap R E))).map
        (T.leg i s.1 ≫ T.mulMap (2 * α)))
      s.2 (localTerm Φ φ₀ (2 * α) (zf s : Matrix n n E).charpoly (μf s)) ∧
    (localTerm Φ φ₀ (2 * α) (zf s : Matrix n n E).charpoly (μf s)).eval 1 ≠ 0 := by
  obtain ⟨hf, hc⟩ := hzμ s hs
  obtain ⟨g, -, hgq⟩ := exists_eq_mk_of_toFunction_ne_zero hs.1
  have hsep := separable_of_toFunction_ne_zero hb hf.ne_zero
  refine ⟨?_, ?_⟩
  · have := T.isTangentPoly i g (hgq ▸ hleg _ hs.1) (2 * α) (lift s.2) (zf s) (μf s) hsep
      hf.reflection_eq (hf.isLevelIso g (hc.trans hgq.symm))
    rwa [hlift, hgq] at this
  · rw [eval_one_localTerm_charpoly (2 * α) hsep]
    refine Finset.prod_ne_zero_iff.2 fun j _ ↦ Finset.prod_ne_zero_iff.2 fun σ _ ↦
      (map_ne_zero σ).2 ?_
    rw [coe_two_mul_apply]
    exact GeneralLinearGroup.det_one_sub_two_mul_smul_ne_zero
      (integral_of_toFunction_ne_zero hf.ne_zero) (α j)

/-- **The count over one orbit**: for a coincidence `t`, the number of coincidences in the orbit of
`t`, times the local term of `t` in degree `h` divided by its value at `1`, is `#Δ_i` times the
marked count term of the orbit. -/
private theorem card_fibre_smul (hzμ : T.IsPairChoice b i α lift zf μf) {t}
    (ht : t ∈ T.coincidences b i α) (h : ℕ) :
    Nat.card {s ∈ T.coincidences b i α |
      markedOrbit 𝔑 (lift s.2).frame (zf s) (μf s) =
        markedOrbit 𝔑 (lift t.2).frame (zf t) (μf t)} •
      (toFunction b t.1.out *
        (localTerm Φ φ₀ (2 * α) (zf t : Matrix n n E).charpoly (μf t)).coeff h /
        (localTerm Φ φ₀ (2 * α) (zf t : Matrix n n E).charpoly (μf t)).eval 1) =
      (Nat.card (T.deckGroup i) : ℂ) * countTerm Φ φ₀ (similitudePrincipalLevel E n 𝔑)
        (fun y μ ↦ GeneralLinearGroup.markedReflection y φ₀ μ) (toFunction b)
        (fun P μ ↦ (localTerm Φ φ₀ (2 * α) P μ).coeff h)
        (markedOrbit 𝔑 (lift t.2).frame (zf t) (μf t)) := by
  classical
  obtain ⟨hf, hc⟩ := hzμ t ht
  have hsep := separable_of_toFunction_ne_zero hb hf.ne_zero
  have hev := (T.isTangentPoly_localTerm hb hleg hlift hzμ ht).2
  -- the number of solutions modulo the lattice is the value at `1` of the local term
  have hN : ((∏ j, Nat.card (SolutionQuotient Φ (lift t.2).frame (zf t) (α j)) : ℕ) : ℂ) =
      (localTerm Φ φ₀ (2 * α) (zf t : Matrix n n E).charpoly (μf t)).eval 1 := by
    rw [eval_one_localTerm_charpoly (2 * α) hsep, Nat.cast_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [CMType.card_solutionLattice_quotient (integral_of_toFunction_ne_zero hf.ne_zero) Φ (α j),
      coe_two_mul_apply]
  rw [T.card_fibre h𝔑 hb hleg hlift hzμ ht, countTerm_markedOrbit,
    ite_eq_left (hf.reflection_eq ▸ (lift t.2).isSignedFrame),
    HeckeCosetModule.toFunction_eq_of_mk_eq b (hc.trans (QuotientGroup.out_eq' t.1).symm),
    nsmul_eq_mul, Nat.cast_mul, hN]
  field_simp

/-- **The count on one level**: if the maps `m_{2α} ∘ p_q` with weights `b(q)` form a null family,
then the marked count terms have finite support for every weight and add up to `0` for the weight
`[X^h] p_{2α, P, μ}`. The coincidences in one orbit number `#Δ_i` times the value at `1` of the
local term. -/
private theorem finite_support_and_finsum_countTerm_eq_zero [Nonempty n] {h : ℕ}
    (hnull : IsNullFamily ((φ₀ : E →+* ℂ).comp (algebraMap R E))
      (fun q ↦ T.leg i q ≫ T.mulMap (2 * α)) (fun q ↦ toFunction b q.out) T.dimension h) :
    (∀ ω : E[X] → n → ℂ, (Function.support (countTerm Φ φ₀ (similitudePrincipalLevel E n 𝔑)
      (fun y μ ↦ GeneralLinearGroup.markedReflection y φ₀ μ) (toFunction b) ω)).Finite) ∧
    ∑ᶠ c, countTerm Φ φ₀ (similitudePrincipalLevel E n 𝔑)
      (fun y μ ↦ GeneralLinearGroup.markedReflection y φ₀ μ) (toFunction b)
      (fun P μ ↦ (localTerm Φ φ₀ (2 * α) P μ).coeff h) c = 0 := by
  choose! zf μf hpair using fun s (hs : s ∈ T.coincidences b i α) ↦
    (T.mem_coincidences_iff hb hleg hlift).1 hs
  have hzμ : T.IsPairChoice b i α lift zf μf := fun s hs ↦ hpair s hs
  obtain ⟨hfin, hsum⟩ := isNullFamily_iff.1 hnull _
    (fun s ↦ localTerm Φ φ₀ (2 * α) (zf s : Matrix n n E).charpoly (μf s))
    fun s hs hy ↦ T.isTangentPoly_localTerm hb hleg hlift hzμ ⟨hs, hy⟩
  rw [← T.coincidences_eq] at hfin hsum
  have hsupp (ω : E[X] → n → ℂ) := fun c (hc : c ∈ Function.support _) ↦
    T.mem_image_of_countTerm_ne_zero h𝔑 hb hleg hlift hzμ (ω := ω) hc
  refine ⟨fun ω ↦ (hfin.image _).subset (hsupp ω), ?_⟩
  -- group the null family by orbits
  have h₁ := hfin.finsum_mem_image_eq_of_card_fiber_nsmul
    (H := fun t ↦ toFunction b t.1.out *
      (localTerm Φ φ₀ (2 * α) (zf t : Matrix n n E).charpoly (μf t)).coeff h /
        (localTerm Φ φ₀ (2 * α) (zf t : Matrix n n E).charpoly (μf t)).eval 1)
    (F := fun c ↦ (Nat.card (T.deckGroup i) : ℂ) * countTerm Φ φ₀ (similitudePrincipalLevel E n 𝔑)
      (fun y μ ↦ GeneralLinearGroup.markedReflection y φ₀ μ) (toFunction b)
      (fun P μ ↦ (localTerm Φ φ₀ (2 * α) P μ).coeff h) c)
    (fun s ↦ markedOrbit 𝔑 (lift s.2).frame (zf s) (μf s))
    fun t ht ↦ T.card_fibre_smul h𝔑 hb hleg hlift hzμ ht h
  rw [hsum, ← mul_finsum_mem] at h₁
  have h₀ := (mul_eq_zero.1 h₁).resolve_left (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  rwa [finsum_mem_def, Set.indicator_eq_self.2 (hsupp _)] at h₀

end Count

/-- A level on which an eventual property holds and whose set `s_i` contains the cosets where `b`
does not vanish. -/
private theorem exists_level {P : Finset ((𝓞 E)⁰ × unitarySimilitudesPlus E n) → Prop}
    (hP : ∀ᶠ i in Filter.atTop, P i) :
    ∃ i, P i ∧ ∀ q : GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑, toFunction b q.out ≠ 0 →
      q ∈ T.legIndices i := by
  have hfin : (Function.support fun q : GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑 ↦
      toFunction b q.out).Finite := by
    simpa only [← HeckeCosetModule.toFunction_apply] using
      HeckeCosetModule.finite_support_sum_mul_indicator_doubleCoset_on_quotient b
        fun _ _ ↦ inferInstance
  obtain ⟨i, hi, hleg⟩ := (hP.and ((Filter.eventually_all_finite hfin).2 fun q hq ↦
    (T.eventually_translate (mem_unitarySimilitudesPlus_of_toFunction_ne_zero hq) ∅).mono
      fun _ h ↦ h.1)).exists
  exact ⟨i, hi, fun q hq ↦ by simpa using hleg q hq⟩

/-- **The Lefschetz count over marked pairs.** Let `𝔑` be a neat level and `b` an element of the
Hecke ring of `(K(𝔑), GU⁺)` over `ℂ`. If, on all large levels `i` and for all `α ∈ 𝓞_Eᶥ`, the
maps `m_α ∘ p_q : W_i ⟶ Z`, `q ∈ GL_n(𝔸_f) ⧸ K(𝔑)`, with the weights `b(q)` form a null family of
the relative dimension of `Z` in degree `h`, then `b` is `h`-null. -/
theorem isNullHecke_of_isNullFamily (h𝔑 : IsNeatLevel Φ φ₀ n 𝔑) {h : ℕ}
    (hb : ∀ᶠ i in Filter.atTop, ∀ α : ι → 𝓞 E,
      IsNullFamily ((φ₀ : E →+* ℂ).comp (algebraMap R E)) (fun q ↦ T.leg i q ≫ T.mulMap α)
        (fun q ↦ toFunction b q.out) T.dimension h) :
    IsNullHecke Φ φ₀ ι h b := by
  intro hreg
  rcases isEmpty_or_nonempty n with hn | hn
  · -- without marks there are no marked triples
    have : IsEmpty (MarkedTriple n E (GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑) n) :=
      ⟨fun t ↦ isEmptyElim t.mark⟩
    exact ⟨Set.toFinite _, fun α ↦ finsum_of_isEmpty _⟩
  obtain ⟨i, hnull, hleg⟩ := T.exists_level hb
  choose lift hlift using T.point_surjective i
  have key (α : ι → 𝓞 E) :=
    T.finite_support_and_finsum_countTerm_eq_zero h𝔑 hreg hleg hlift (hnull (2 * α))
  exact ⟨(key 0).1 1, fun α ↦ (key α).2⟩

end KugaSatoModel

end TauCeti
