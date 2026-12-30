/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue.Level
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Kernel
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
import TauCeti.LinearAlgebra.Matrix.Vec
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Levels cut out by reduction at a family of places

Let `E` be a CM field, `G_f = U(1_n)(𝔸_f)` its finite adelic unitary group and
`K₀ = G_f ∩ GL_n(Ô)` (`TauCeti.integralAdelicUnitaryGroup`). At a finite place `w` with ring of
integers `𝒪_w` and residue field `k_w`, the component `g_w` of `g ∈ K₀` lies in `GL_n(𝒪_w)`
(`TauCeti.integralAdelicUnitaryGroup.integralProj`), and reducing it modulo the maximal ideal gives
a homomorphism `K₀ → GL_n(k_w)`. For any family `w : σ → HeightOneSpectrum (𝓞 E)` of finite places
this gives the **reduction**

`red : K₀ → ∏ᵢ GL_n(k_{wᵢ})`,

and for a subgroup `H` of the product the **level cut out by `H`** is `K_H = red⁻¹(H)`, read as a
subgroup of `G_f`. These are the levels of algebraic modular forms with prescribed behaviour at a
family of places: a character of `H` gives a character of `K_H` through `red`.

When the places are pairwise distinct and no `wᵢ` is conjugate to any `wⱼ` (so in particular every
`wᵢ` is split), the reduction is surjective — without assuming the family is finite — already on
the elements of `K₀` supported on the places `wᵢ` and their conjugates: we choose integral lifts
independently at each `wᵢ`, place their conjugate inverse transposes at `conj wᵢ`, and put `1`
elsewhere. Hence the index of `K_H` in `K₀` is the index of `H` in `∏ᵢ GL_n(k_{wᵢ})`.

For finitely many places, `K_H` is a level (an open subgroup of `K₀`): it contains the principal
level `K(N)` (`TauCeti.principalUnitaryLevel`) of every ideal `N` contained in all the `wᵢ`. It
also contains every element of `K₀` that is trivial at all the `wᵢ`.

## Main definitions

* `TauCeti.integralAdelicUnitaryGroup.residueProj E ι w`: the reduction `K₀ → GL_n(k_w)`.
* `TauCeti.integralAdelicUnitaryGroup.residuePi E ι w`: for a family of places `w : σ → _`, the
  reduction `K₀ → ∏ᵢ GL_n(k_{wᵢ})`.
* `TauCeti.residueLevel E ι w H`: the level `K_H = red⁻¹(H)`, as a subgroup of `G_f`.

## Main results

* `TauCeti.integralAdelicUnitaryGroup.residueProj_eq_map_integralAdelicUnitaryReduction`: at a
  place `w` dividing `N`, the reduction at `w` is the reduction modulo `NÔ` followed by the residue
  map `Ô ⧸ NÔ → k_w`.
* `TauCeti.integralAdelicUnitaryGroup.map_quotientCompletedIdealResidue_kronecker_mulVec`: at a
  place `w` dividing `N`, reducing the Kronecker action `([k']⁻¹ ⊗ [k]ᵀ) *ᵥ y` gives
  `(k' mod w)⁻¹ * (y mod w) * (k mod w)`.
* `TauCeti.integralAdelicUnitaryGroup.residuePi_integralAdelicUnitaryGroupEquiv`: the reduction
  of an integral unitary matrix in `K₀` is its reduction as a matrix over `Ô`.
* `TauCeti.integralAdelicUnitaryGroup.exists_mem_supportedOn_residuePi_eq`,
  `TauCeti.integralAdelicUnitaryGroup.residuePi_surjective`: for any family of places pairwise
  distinct and pairwise non-conjugate, the reduction is surjective, already on the elements
  supported on the places and their conjugates. This follows from the lifting of local integral
  components (`TauCeti.integralAdelicUnitaryGroup.exists_mem_supportedOn_integralProj_eq`).
* `TauCeti.integralAdelicUnitaryGroup.residueProj_apply_eq_one_apply_iff`: an entry of the reduction
  at `w` is that of `1` exactly when the entry of `g_w - 1` has valuation `< 1`.
* `TauCeti.integralAdelicUnitaryGroup.residueProj_eq_one_of_mem_supportedOn`,
  `TauCeti.integralAdelicUnitaryGroup.residuePi_eq_one_of_mem_supportedOn`: an integral point
  supported on `S` reduces to `1` outside `S`.
* `TauCeti.relIndex_residueLevel`: under the same hypotheses, `[K₀ : K_H] = [∏ᵢ GL_n(k_{wᵢ}) : H]`.
* `TauCeti.integralAdelicUnitaryGroup.ker_residuePi`: for a family with finite range, the kernel
  of reduction is the principal level of the product of the distinct primes in the range.
* `TauCeti.integralAdelicUnitaryGroup.residueProj_eq_one_of_mem_principalUnitaryLevel`: an element
  of `K(N)` reduces to `1` at the places dividing `N`.
* `TauCeti.principalUnitaryLevel_le_residueLevel`: `K(N) ⊆ K_H` when `N ⊆ wᵢ` for every `i`.
* `TauCeti.isUnitaryLevel_residueLevel`: for a family with finite range, `K_H` is a level.
* `TauCeti.inf_supportedOn_compl_le_residueLevel`: `K_H` contains the elements of `K₀` trivial at
  every `wᵢ`.

## References

* V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory*, Academic Press (1994),
  Chapter 5.
* B. H. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), 61–93.

## Attribution

The reduction at a family of places and the levels it cuts out follow `New.levelOf`,
`New.isOpen_levelOf`, `New.exists_reduceFamily_eq`, `New.relIndex_levelOf` and
`New.inf_trivialOn_le_levelOf` in the file `src/Lib/Adelic/Unitary/CongruenceLevels.lean` of
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC); the
formalization here is independent of that code. Identifying the kernel with the principal level
supports the action by lifts in `New.Data.principalRep` in
[`New/UpperBound/Objects/Rows.lean` at `72fead1`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/Rows.lean).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField NumberField.IsCMField
open IsLocalRing
open scoped Kronecker NumberField.AdeleRing WithZero

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

namespace integralAdelicUnitaryGroup

open finiteAdelicUnitaryGroup

/-! ### Reduction at a place and at a family of places -/

variable (E ι) in
/-- The **reduction** `K₀ → GL_n(k_w)` at a finite place `w`: the integral component `g_w` modulo
the maximal ideal of `𝒪_w`. -/
def residueProj (w : HeightOneSpectrum (𝓞 E)) :
    integralAdelicUnitaryGroup E ι →* GL ι (ResidueField (w.adicCompletionIntegers E)) :=
  (GeneralLinearGroup.map (residue (w.adicCompletionIntegers E))).comp (integralProj E ι w)

/-- The reduction at `w` is the reduction of the integral component at `w`. -/
theorem residueProj_apply (w : HeightOneSpectrum (𝓞 E)) (g : integralAdelicUnitaryGroup E ι) :
    residueProj E ι w g =
      GeneralLinearGroup.map (residue (w.adicCompletionIntegers E)) (integralProj E ι w g) :=
  (rfl)

/-- At a place `w` dividing `N`, the reduction at `w` factors through the reduction modulo `NÔ`:
it is the reduction modulo `NÔ` followed by the residue map `Ô ⧸ NÔ → k_w`. -/
theorem residueProj_eq_map_integralAdelicUnitaryReduction {N : Ideal (𝓞 E)}
    {w : HeightOneSpectrum (𝓞 E)} (h : N ≤ w.asIdeal) (g : integralAdelicUnitaryGroup E ι) :
    residueProj E ι w g = GeneralLinearGroup.map (w.quotientCompletedIdealResidue E h)
      (integralAdelicUnitaryReduction E ι N g) := by
  ext i j
  rw [residueProj_apply, GeneralLinearGroup.map_apply, GeneralLinearGroup.map_apply,
    integralAdelicUnitaryReduction_apply_apply, quotientCompletedIdealResidue_mk]
  exact congrArg _ (Subtype.ext (by
    rw [coe_integralProj_apply, FiniteAdeleRing.coe_integralProj_apply]))

open FiniteAdeleRing in
/-- Reducing the Kronecker action `([k']⁻¹ ⊗ [k]ᵀ) *ᵥ y` at a place `w` dividing `N` gives
`(k' mod w)⁻¹ * (y mod w) * (k mod w)`. -/
theorem map_quotientCompletedIdealResidue_kronecker_mulVec {κ : Type*} [Fintype κ] [DecidableEq κ]
    {N : Ideal (𝓞 E)} {w : HeightOneSpectrum (𝓞 E)} (hw : N ≤ w.asIdeal)
    (k : integralAdelicUnitaryGroup E ι) (k' : integralAdelicUnitaryGroup E κ)
    (y : κ × ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E N) :
    (Matrix.of (Function.curry
        ((((integralAdelicUnitaryReduction E κ N k')⁻¹ : GL κ _) : Matrix κ κ _) ⊗ₖ
          ((integralAdelicUnitaryReduction E ι N k : GL ι _) : Matrix ι ι _)ᵀ *ᵥ y))).map
        (w.quotientCompletedIdealResidue E hw) =
      (↑(residueProj E κ w k')⁻¹ : Matrix κ κ (ResidueField (w.adicCompletionIntegers E))) *
        (Matrix.of (Function.curry y)).map (w.quotientCompletedIdealResidue E hw) *
        (residueProj E ι w k : Matrix ι ι (ResidueField (w.adicCompletionIntegers E))) := by
  have hmul : Matrix.of (Function.curry
      ((((integralAdelicUnitaryReduction E κ N k')⁻¹ : GL κ _) : Matrix κ κ _) ⊗ₖ
        ((integralAdelicUnitaryReduction E ι N k : GL ι _) : Matrix ι ι _)ᵀ *ᵥ y)) =
      (((integralAdelicUnitaryReduction E κ N k')⁻¹ : GL κ _) : Matrix κ κ _) *
        Matrix.of (Function.curry y) *
        ((integralAdelicUnitaryReduction E ι N k : GL ι _) : Matrix ι ι _) := by
    -- `Matrix.of` is definitionally the identity on functions, so
    -- `Function.uncurry (Matrix.of (Function.curry y)) = y` (`Function.uncurry_curry`) and
    -- `Matrix.of (Function.curry (Function.uncurry Z)) = Z` (`Function.curry_uncurry`).
    have hy : y = Function.uncurry (Matrix.of (Function.curry y)) :=
      (Function.uncurry_curry y).symm
    conv_lhs => rw [hy, Matrix.kronecker_mulVec_uncurry, Matrix.transpose_transpose]
    exact Function.curry_uncurry _
  rw [hmul, Matrix.map_mul, Matrix.map_mul,
    residueProj_eq_map_integralAdelicUnitaryReduction hw,
    residueProj_eq_map_integralAdelicUnitaryReduction hw,
    ← (GeneralLinearGroup.map _).map_inv,
    GeneralLinearGroup.val_map_apply, GeneralLinearGroup.val_map_apply]

open FiniteAdeleRing in
/-- The residue of an integral scalar matrix is the scalar matrix of the reduced idele. -/
theorem residueProj_eq_scalar {g : integralAdelicUnitaryGroup E ι} {z : integralUnits (𝓞 E) E}
    (hg : ((g : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) =
      GeneralLinearGroup.scalar ι (z : (𝔸ᶠ[E])ˣ)) (v : HeightOneSpectrum (𝓞 E)) :
    residueProj E ι v g = GeneralLinearGroup.scalar ι (v.integralUnitsReduction z) := by
  let a : (v.adicCompletionIntegers E).unitGroup :=
    ⟨unitsProj E v z, (Valuation.mem_unitGroup_iff _ Valued.v _).2 (by
      rw [coe_unitsProj_apply]
      exact mem_integralUnits_iff.1 z.property v)⟩
  have hlocal : integralProj E ι v g =
      GeneralLinearGroup.scalar ι ((v.adicCompletionIntegers E).unitGroupMulEquiv a) := by
    rw [integralProj_eq_iff, finiteAdelicUnitaryGroup.proj_eq_scalar hg,
      GeneralLinearGroup.map_scalar]
    apply congrArg (GeneralLinearGroup.scalar ι) ∘ Units.ext
    simp [a]
  rw [residueProj_apply, hlocal, GeneralLinearGroup.map_scalar,
    integralUnitsReduction_eq_of_unitsProj_eq v z a rfl]
  exact congrArg (GeneralLinearGroup.scalar ι) (Units.ext
    (ValuationSubring.coe_unitGroupToResidueFieldUnits_apply _ _).symm)

/-- The reduction at `w` of the determinant of `k ∈ K₀` is the determinant of the reduction
`k mod w`. -/
@[simp]
theorem integralUnitsReduction_det (w : HeightOneSpectrum (𝓞 E))
    (k : integralAdelicUnitaryGroup E ι) :
    w.integralUnitsReduction ⟨_, det_mem_integralUnits k⟩ =
      GeneralLinearGroup.det (residueProj E ι w k) := by
  obtain ⟨a, rfl⟩ := (integralAdelicUnitaryGroupEquiv E ι).surjective k
  refine Units.ext ?_
  rw [← w.residue_integralProj_units _ ⟨_, det_mem_integralUnits _⟩
    (det_integralAdelicUnitaryGroupEquiv a).symm, residueProj_apply,
    integralProj_integralAdelicUnitaryGroupEquiv, GeneralLinearGroup.map_det,
    GeneralLinearGroup.map_det]
  simp

/-- An entry of the reduction of `g ∈ K₀` at `w` is that of `1` exactly when the corresponding
entry of `g_w - 1` lies in the maximal ideal of `𝒪_w`, that is has valuation `< 1`. -/
theorem residueProj_apply_eq_one_apply_iff {w : HeightOneSpectrum (𝓞 E)}
    {g : integralAdelicUnitaryGroup E ι} (i j : ι) :
    (residueProj E ι w g : Matrix ι ι (ResidueField (w.adicCompletionIntegers E))) i j =
        (1 : Matrix ι ι (ResidueField (w.adicCompletionIntegers E))) i j ↔
      Valued.v ((proj E ι w g : Matrix ι ι (w.adicCompletion E)) i j -
        (1 : Matrix ι ι (w.adicCompletion E)) i j) < 1 := by
  have h1 : (1 : Matrix ι ι (ResidueField (w.adicCompletionIntegers E))) i j =
      residue (w.adicCompletionIntegers E) ((1 : Matrix ι ι (w.adicCompletionIntegers E)) i j) :=
    (Matrix.ext_iff.mpr (Matrix.map_one (residue (w.adicCompletionIntegers E)) (map_zero _)
      (map_one _)) i j).symm
  rw [h1, residueProj_apply, GeneralLinearGroup.map_apply]
  -- `𝒪_w` is by definition the valuation subring of the valuation `Valued.v` of `E_w`.
  refine (Valuation.residue_eq_residue_iff_sub_lt_one
    (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰)).trans ?_
  rw [coe_integralProj_apply, proj_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [one_apply_ne hij]

/-- `g ∈ K₀` reduces to `1` at `w` exactly when every entry of `g_w - 1` lies in the maximal ideal
of `𝒪_w`, that is has valuation `< 1`. -/
theorem residueProj_eq_one_iff {w : HeightOneSpectrum (𝓞 E)}
    {g : integralAdelicUnitaryGroup E ι} :
    residueProj E ι w g = 1 ↔
      ∀ i j, Valued.v ((proj E ι w g : Matrix ι ι (w.adicCompletion E)) i j -
        (1 : Matrix ι ι (w.adicCompletion E)) i j) < 1 := by
  rw [GeneralLinearGroup.ext_iff]
  exact forall₂_congr fun i j ↦ by
    simpa only [Units.val_one] using residueProj_apply_eq_one_apply_iff i j

/-- The reductions of an integral unitary matrix at conjugate places have the same order. -/
theorem orderOf_residueProj_conjPlace (g : integralAdelicUnitaryGroup E ι)
    (w : HeightOneSpectrum (𝓞 E)) :
    orderOf (residueProj E ι w.conjPlace g) = orderOf (residueProj E ι w g) := by
  have transfer (v : HeightOneSpectrum (𝓞 E)) (a : integralAdelicUnitaryGroup E ι)
      (h : residueProj E ι v a = 1) : residueProj E ι v.conjPlace a = 1 := by
    have hi : residueProj E ι v a⁻¹ = 1 := by rw [map_inv, h, inv_one]
    apply residueProj_eq_one_iff.mpr
    intro i j
    let σ := adicCompletionCongr v v.conjPlace (complexConj E).toRingEquiv (valuation_conjPlace v)
    have h₁ : σ ((1 : Matrix ι ι (v.adicCompletion E)) j i) =
        (1 : Matrix ι ι (v.conjPlace.adicCompletion E)) i j := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij, ne_comm]
    rw [proj_conjPlace_apply, ← h₁, ← map_sub, valued_adicCompletionCongr, ← map_inv]
    exact residueProj_eq_one_iff.mp hi j i
  rw [orderOf_eq_orderOf_iff]
  intro k
  simp only [← map_pow]
  refine ⟨fun h ↦ ?_, transfer w (g ^ k)⟩
  have he := congrArg (fun v ↦ residueProj E ι v (g ^ k) = 1) (conjPlace_conjPlace w)
  exact he.mp (transfer w.conjPlace (g ^ k) h)

variable (E ι) in
/-- The **reduction** `K₀ → ∏ᵢ GL_n(k_{wᵢ})` at a family `w` of finite places. -/
def residuePi {σ : Type*} (w : σ → HeightOneSpectrum (𝓞 E)) :
    integralAdelicUnitaryGroup E ι →* ∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)) :=
  MonoidHom.pi fun i ↦ residueProj E ι (w i)

/-- The component at `i` of the reduction at a family `w` is the reduction at `w i`. -/
@[simp]
theorem residuePi_apply {σ : Type*} (w : σ → HeightOneSpectrum (𝓞 E))
    (g : integralAdelicUnitaryGroup E ι) (i : σ) :
    residuePi E ι w g i = residueProj E ι (w i) g :=
  (rfl)

open FiniteAdeleRing in
/-- The reduction at a family of places of an integral unitary matrix `a` over `Ô`, read in
`K₀`, is its reduction as a matrix over `Ô`. -/
@[simp]
theorem residuePi_integralAdelicUnitaryGroupEquiv {σ : Type*}
    (w : σ → HeightOneSpectrum (𝓞 E)) (a : unitarySubgroup (GL ι (integralAdeles (𝓞 E) E))) :
    residuePi E ι w (integralAdelicUnitaryGroupEquiv E ι a) =
      integralGLResiduePi E ι w a := by
  funext i
  rw [integralGLResiduePi_apply, residuePi_apply,
    residueProj_apply,
    integralProj_integralAdelicUnitaryGroupEquiv]

open FiniteAdeleRing in
/-- For a family with finite range, the kernel of reduction is the principal level of the product
of the distinct primes in the range, viewed inside the integral adelic group. -/
theorem ker_residuePi {σ : Type*} (w : σ → HeightOneSpectrum (𝓞 E))
    (hw : (Set.range w).Finite) :
    (residuePi E ι w).ker =
      (principalUnitaryLevel E ι (∏ v ∈ hw.toFinset, v.asIdeal)).subgroupOf
        (integralAdelicUnitaryGroup E ι) := by
  ext g
  obtain ⟨a, rfl⟩ := (integralAdelicUnitaryGroupEquiv E ι).surjective g
  rw [MonoidHom.mem_ker, residuePi_integralAdelicUnitaryGroupEquiv, ← MonoidHom.mem_ker,
    ker_integralGLResiduePi E ι w hw, Subgroup.mem_subgroupOf, principalUnitaryLevel_def,
    Subgroup.mem_subgroupOf, Subgroup.mem_map]
  simp only [coe_integralAdelicUnitaryGroupEquiv, (integralGL_injective E ι).eq_iff,
    exists_eq_right]

/-- An integral matrix inserted at a split place reduces to its residue matrix at that coordinate
and to the identity at every other specified place, provided neither split component occurs
elsewhere in the family. -/
@[simp]
theorem residuePi_ofSplitPlace {σ : Type*} [DecidableEq σ]
    {w : σ → HeightOneSpectrum (𝓞 E)} {x : σ}
    (hw : ∀ j ≠ x, w j ≠ w x) (hc : ∀ j, (w x).conjPlace ≠ w j)
    (k : GL ι ((w x).adicCompletionIntegers E)) :
    residuePi E ι w (ofSplitPlace E ι (w x) (hc x) k) =
      Pi.mulSingle x (GeneralLinearGroup.map (residue _) k) := by
  ext j : 1
  rw [residuePi_apply, residueProj_apply]
  by_cases hj : j = x
  · subst j
    rw [Pi.mulSingle_eq_same, integralProj_ofSplitPlace_self]
  · rw [Pi.mulSingle_eq_of_ne hj,
      integralProj_ofSplitPlace_of_ne (hc x) (hw j hj) (hc j).symm, map_one]

/-! ### Surjectivity of the reduction at split places -/

/-- **The reduction at places pairwise distinct and non-conjugate is surjective**, already on the
elements of `K₀` supported on the places `wᵢ` and their conjugates. Here `w` is an arbitrary family
of finite places with `wᵢ ≠ wⱼ` for `i ≠ j` and `conj wᵢ ≠ wⱼ` for all `i, j` (so every `wᵢ` is
split). -/
theorem exists_mem_supportedOn_residuePi_eq {σ : Type*}
    {w : σ → HeightOneSpectrum (𝓞 E)} (hw : Function.Injective w)
    (hconj : ∀ i j, (w i).conjPlace ≠ w j)
    (x : ∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E))) :
    ∃ g : integralAdelicUnitaryGroup E ι,
      (g : finiteAdelicUnitaryGroup E ι) ∈
          supportedOn E ι (⋃ i, {w i, (w i).conjPlace}) ∧
        residuePi E ι w g = x := by
  have hlift : ∀ i, ∃ k : GL ι ((w i).adicCompletionIntegers E),
      GeneralLinearGroup.map (residue ((w i).adicCompletionIntegers E)) k = x i := fun i ↦
    GeneralLinearGroup.map_surjective (residue ((w i).adicCompletionIntegers E))
      residue_surjective (x i)
  choose k hk using hlift
  obtain ⟨g, hsupp, hproj⟩ := exists_mem_supportedOn_integralProj_eq hw hconj k
  exact ⟨g, hsupp, funext fun i ↦ by rw [residuePi_apply, residueProj_apply, hproj i, hk i]⟩

/-- **The reduction at places pairwise distinct and non-conjugate is surjective.** -/
theorem residuePi_surjective {σ : Type*} {w : σ → HeightOneSpectrum (𝓞 E)}
    (hw : Function.Injective w) (hconj : ∀ i j, (w i).conjPlace ≠ w j) :
    Function.Surjective (residuePi E ι w) := fun x ↦
  (exists_mem_supportedOn_residuePi_eq hw hconj x).imp fun _ ↦ And.right

/-- An integral point supported on a set `S` of places reduces to `1` at every place outside
`S`. -/
theorem residueProj_eq_one_of_mem_supportedOn {S : Set (HeightOneSpectrum (𝓞 E))}
    {g : integralAdelicUnitaryGroup E ι}
    (hg : (g : finiteAdelicUnitaryGroup E ι) ∈ supportedOn E ι S) {u : HeightOneSpectrum (𝓞 E)}
    (hu : u ∉ S) : residueProj E ι u g = 1 := by
  rw [residueProj_apply, integralProj_eq_iff.2 ((mem_supportedOn_iff.1 hg u hu).trans
    (map_one _).symm), map_one]

/-- An integral element supported on a set `S` of places reduces to `1` at a family of places
outside `S`. -/
theorem residuePi_eq_one_of_mem_supportedOn {σ : Type*} (w : σ → HeightOneSpectrum (𝓞 E))
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : ∀ i, w i ∉ S) {g : integralAdelicUnitaryGroup E ι}
    (hg : (g : finiteAdelicUnitaryGroup E ι) ∈ supportedOn E ι S) : residuePi E ι w g = 1 :=
  funext fun i ↦ by
    rw [residuePi_apply, residueProj_eq_one_of_mem_supportedOn hg (hS i), Pi.one_apply]

end integralAdelicUnitaryGroup

open integralAdelicUnitaryGroup finiteAdelicUnitaryGroup

/-! ### The level cut out by a subgroup of the reductions -/

variable (E ι) in
/-- The **level cut out by** a subgroup `H` of `∏ᵢ GL_n(k_{wᵢ})`, for a family `w` of finite places:
the subgroup `K_H = red⁻¹(H)` of `K₀`, read as a subgroup of `G_f`, where `red` is the reduction at
the places `wᵢ`. -/
def residueLevel {σ : Type*} (w : σ → HeightOneSpectrum (𝓞 E))
    (H : Subgroup (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)))) :
    Subgroup (finiteAdelicUnitaryGroup E ι) :=
  (H.comap (residuePi E ι w)).map (integralAdelicUnitaryGroup E ι).subtype

/-- The residue level is the inverse image of `H` under reduction, included into the finite
adelic unitary group. -/
theorem residueLevel_def {σ : Type*} (w : σ → HeightOneSpectrum (𝓞 E))
    (H : Subgroup (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)))) :
    residueLevel E ι w H =
      (H.comap (residuePi E ι w)).map (integralAdelicUnitaryGroup E ι).subtype :=
  (rfl)

variable {σ : Type*} {w : σ → HeightOneSpectrum (𝓞 E)}
  {H : Subgroup (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)))}

/-- `g ∈ G_f` lies in `K_H` exactly when `g ∈ K₀` and the reduction of `g` lies in `H`. -/
theorem mem_residueLevel_iff {g : finiteAdelicUnitaryGroup E ι} :
    g ∈ residueLevel E ι w H ↔
      ∃ hg : g ∈ integralAdelicUnitaryGroup E ι, residuePi E ι w ⟨g, hg⟩ ∈ H := by
  simp only [residueLevel, Subgroup.mem_map, Subgroup.mem_comap, Subgroup.coe_subtype]
  exact ⟨fun ⟨k, hk, hkg⟩ ↦ hkg ▸ ⟨k.property, hk⟩, fun ⟨hg, hgH⟩ ↦ ⟨⟨g, hg⟩, hgH, rfl⟩⟩

/-- An element of `K₀` lies in `K_H` exactly when its reduction lies in `H`. -/
@[simp]
theorem coe_mem_residueLevel_iff {g : integralAdelicUnitaryGroup E ι} :
    (g : finiteAdelicUnitaryGroup E ι) ∈ residueLevel E ι w H ↔ residuePi E ι w g ∈ H :=
  mem_residueLevel_iff.trans ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨g.property, h⟩⟩

/-- If the level requires the identity at `w j` and the matrix reduces to the identity away from
that conjugate pair at all tested places, its powers return to the level exactly at multiples
of the order of its reduction at `w j`. -/
theorem integralAdelicUnitaryGroup.pow_mem_residueLevel_iff_orderOf_residueProj_dvd
    (g : integralAdelicUnitaryGroup E ι) (w : σ → HeightOneSpectrum (𝓞 E)) (j : σ)
    {H : Subgroup (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)))}
    (hH : ∀ a ∈ H, a j = 1)
    (hs : ∀ i, w i ≠ w j → w i ≠ (w j).conjPlace → residueProj E ι (w i) g = 1) (k : ℕ) :
    (g : finiteAdelicUnitaryGroup E ι) ^ k ∈ residueLevel E ι w H ↔
      orderOf (residueProj E ι (w j) g) ∣ k := by
  rw [← Subgroup.coe_pow, coe_mem_residueLevel_iff]
  constructor
  · intro hm
    simpa only [orderOf_dvd_iff_pow_eq_one, ← map_pow, residuePi_apply] using hH _ hm
  · intro hj
    suffices residuePi E ι w (g ^ k) = 1 by rw [this]; exact H.one_mem
    funext i
    rw [residuePi_apply, Pi.one_apply, map_pow, ← orderOf_dvd_iff_pow_eq_one]
    rcases eq_or_ne (w i) (w j) with he | he
    · rwa [he]
    rcases eq_or_ne (w i) (w j).conjPlace with hc | hc
    · rwa [hc, orderOf_residueProj_conjPlace]
    simp [hs i he hc]

variable (E ι w) in
/-- `K_H` is contained in `K₀`. -/
theorem residueLevel_le_integralAdelicUnitaryGroup (H) :
    residueLevel E ι w H ≤ integralAdelicUnitaryGroup E ι :=
  fun _ hg ↦ (mem_residueLevel_iff.1 hg).1

variable (E ι w) in
/-- `K_H` is monotone in `H`. -/
theorem residueLevel_mono : Monotone (residueLevel E ι w) :=
  fun _ _ hHH' ↦ Subgroup.map_mono (Subgroup.comap_mono hHH')

variable (E ι w) in
/-- The level cut out by the whole product is `K₀`. -/
@[simp]
theorem residueLevel_top : residueLevel E ι w ⊤ = integralAdelicUnitaryGroup E ι := by
  rw [residueLevel, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

/-- The bottom residue level is the simultaneous reduction kernel, embedded into the finite
adelic unitary group. -/
theorem residueLevel_bot_eq_map_ker :
    residueLevel E ι w ⊥ = (residuePi E ι w).ker.map (integralAdelicUnitaryGroup E ι).subtype := by
  rw [residueLevel, MonoidHom.comap_bot]

/-- **`K_H` contains the elements of `K₀` trivial at every `wᵢ`.** -/
theorem inf_supportedOn_compl_le_residueLevel :
    integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (Set.range w)ᶜ ≤ residueLevel E ι w H := by
  rintro g ⟨hg, hgS⟩
  refine mem_residueLevel_iff.2 ⟨hg, ?_⟩
  rw [residuePi_eq_one_of_mem_supportedOn w (g := ⟨g, hg⟩)
    (fun i ↦ Set.notMem_compl_iff.2 (Set.mem_range_self i)) hgS]
  exact H.one_mem

/-- Cutting away a set containing every residue place takes integral elements into the residue
level, since their retained part reduces to the identity at every residue place. -/
theorem cut_compl_mem_residueLevel {S : Set (HeightOneSpectrum (𝓞 E))}
    (hSc : conjPlace ⁻¹' Sᶜ = Sᶜ) (hwS : Set.range w ⊆ S)
    {g : finiteAdelicUnitaryGroup E ι} (hg : g ∈ integralAdelicUnitaryGroup E ι) :
    cut E ι Sᶜ hSc g ∈ residueLevel E ι w H :=
  inf_supportedOn_compl_le_residueLevel ⟨cut_mem_integralAdelicUnitaryGroup hSc hg,
    supportedOn_mono (Set.compl_subset_compl.mpr hwS) (cut_mem_supportedOn hSc g)⟩

/-- The residue level is generated by its part supported off `S` and its part centralizing
that supported subgroup, provided `S` is conjugation-stable and contains every residue place. -/
theorem residueLevel_le_inf_sup_inf_centralizer_supportedOn_compl
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S) (hwS : Set.range w ⊆ S) :
    residueLevel E ι w H ≤ (residueLevel E ι w H ⊓ supportedOn E ι Sᶜ) ⊔
      (residueLevel E ι w H ⊓ Subgroup.centralizer (supportedOn E ι Sᶜ : Set _)) := by
  intro k hk
  have hSc : conjPlace ⁻¹' Sᶜ = Sᶜ := by rw [Set.preimage_compl, hS]
  have he := cut_compl_mul_cut hS k
  have hk₁ : cut E ι Sᶜ hSc k ∈ residueLevel E ι w H :=
    cut_compl_mem_residueLevel hSc hwS (residueLevel_le_integralAdelicUnitaryGroup E ι w H hk)
  have hk₂ : cut E ι S hS k ∈ residueLevel E ι w H := by
    rw [eq_inv_mul_iff_mul_eq.mpr he]
    exact mul_mem (inv_mem hk₁) hk
  rw [← he]
  refine Subgroup.mul_mem_sup (Subgroup.mem_inf.mpr ⟨hk₁, cut_mem_supportedOn hSc k⟩) ?_
  exact Subgroup.mem_inf.mpr ⟨hk₂, Subgroup.mem_centralizer_iff.mpr fun d hd ↦
    commute_of_mem_supportedOn_of_disjoint disjoint_compl_left hd (cut_mem_supportedOn hS k)⟩

open scoped Pointwise in
/-- The part of the residue level supported off a set containing every residue place has
finite relative index with each of its conjugates by elements supported off that set. -/
theorem relIndex_conj_residueLevel_subgroupOf_supportedOn_compl_ne_zero
    {S : Set (HeightOneSpectrum (𝓞 E))} (hwS : Set.range w ⊆ S)
    (g : supportedOn E ι Sᶜ) :
    (ConjAct.toConjAct g • (residueLevel E ι w H).subgroupOf (supportedOn E ι Sᶜ)).relIndex
      ((residueLevel E ι w H).subgroupOf (supportedOn E ι Sᶜ)) ≠ 0 := by
  let D := supportedOn E ι Sᶜ
  let K₀ := integralAdelicUnitaryGroup E ι
  have hlevel : (residueLevel E ι w H).subgroupOf D = K₀.subgroupOf D := by
    ext d
    exact ⟨fun hd ↦ residueLevel_le_integralAdelicUnitaryGroup E ι w H hd, fun hd ↦
      inf_supportedOn_compl_le_residueLevel
        ⟨hd, supportedOn_mono (Set.compl_subset_compl.mpr hwS) d.property⟩⟩
  have hc : ConjAct.toConjAct g • K₀.subgroupOf D =
      (ConjAct.toConjAct (g : finiteAdelicUnitaryGroup E ι) • K₀).subgroupOf D := by
    have hconj {G : Type _} [Group G] (x : G) :
        MulDistribMulAction.toMonoidEnd (ConjAct G) G (ConjAct.toConjAct x) =
          ((MulAut.conj x).toMonoidHom : Monoid.End G) :=
      MonoidHom.ext (ConjAct.toConjAct_smul_eq_mulAut_conj x)
    rw [Subgroup.pointwise_smul_def, Subgroup.pointwise_smul_def, hconj g,
      hconj (g : finiteAdelicUnitaryGroup E ι)]
    simpa only [Subgroup.comap_subtype, Subgroup.subtype_apply] using
      (Subgroup.comap_map_conj K₀ D.subtype g).symm
  rw [hlevel, hc]
  apply Subgroup.relIndex_comap_ne_zero D.subtype
  exact Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact
    (by rw [Subgroup.coe_pointwise_smul]; exact (isOpen_integralAdelicUnitaryGroup E ι).smul _)
    (isCompact_integralAdelicUnitaryGroup E ι)

/-- An element of the principal level `K(N)` reduces to `1` at every place `v` dividing `N`, since
it is congruent to `1` modulo `NÔ`. -/
theorem integralAdelicUnitaryGroup.residueProj_eq_one_of_mem_principalUnitaryLevel {N : Ideal (𝓞 E)}
    {v : HeightOneSpectrum (𝓞 E)} (hN : N ≤ v.asIdeal) {g : finiteAdelicUnitaryGroup E ι}
    (hg : g ∈ principalUnitaryLevel E ι N) :
    residueProj E ι v ⟨g, principalUnitaryLevel_le_integralAdelicUnitaryGroup E ι N hg⟩ = 1 := by
  rw [residueProj_eq_map_integralAdelicUnitaryReduction hN,
    integralAdelicUnitaryReduction_eq_one_iff.2 hg, map_one]

/-- **`K_H` contains the principal level of every ideal contained in all the `wᵢ`**: an element
congruent to `1` modulo `NÔ` has components congruent to `1` modulo the maximal ideal at every
`wᵢ ⊇ N`. -/
theorem principalUnitaryLevel_le_residueLevel {N : Ideal (𝓞 E)} (hN : ∀ i, N ≤ (w i).asIdeal) :
    principalUnitaryLevel E ι N ≤ residueLevel E ι w H := by
  intro g hg
  have hg₀ := principalUnitaryLevel_le_integralAdelicUnitaryGroup E ι N hg
  refine mem_residueLevel_iff.2 ⟨hg₀, ?_⟩
  convert H.one_mem
  exact funext fun i ↦ residueProj_eq_one_of_mem_principalUnitaryLevel (hN i) hg

/-- **For a family with finite range, `K_H` is a level**: an open subgroup of `G_f` contained in
`K₀`. -/
theorem isUnitaryLevel_residueLevel (hw : (Set.range w).Finite) :
    IsUnitaryLevel (residueLevel E ι w H) := by
  refine (isUnitaryLevel_principalUnitaryLevel (N := ∏ p ∈ hw.toFinset, p.asIdeal) ?_).mono
    (principalUnitaryLevel_le_residueLevel fun i ↦ Ideal.prod_le_inf.trans
      (Finset.inf_le (hw.mem_toFinset.2 (Set.mem_range_self i))))
    (residueLevel_le_integralAdelicUnitaryGroup E ι w H)
  rw [← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
  exact fun p _ ↦ p.ne_bot

/-- **The index of the level cut out by `H`.** For any family of places, pairwise distinct and
pairwise non-conjugate, `[K₀ : K_H] = [∏ᵢ GL_n(k_{wᵢ}) : H]`. -/
theorem relIndex_residueLevel (hw : Function.Injective w)
    (hconj : ∀ i j, (w i).conjPlace ≠ w j) :
    (residueLevel E ι w H).relIndex (integralAdelicUnitaryGroup E ι) = H.index := by
  rw [residueLevel, Subgroup.relIndex, ← Subgroup.comap_subtype,
    Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _),
    Subgroup.index_comap_of_surjective _ (residuePi_surjective hw hconj)]

end TauCeti
