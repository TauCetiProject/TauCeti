/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.DeepUnits.Coordinates
public import TauCeti.NumberTheory.LocalField.Unramified.Character
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Submodule
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.NumberTheory.LocalField.Logarithm
import TauCeti.NumberTheory.LocalField.Units.Decomposition
import TauCeti.NumberTheory.Padics.Module
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Additive characters of the multiplicative group of a `p`-adic field

Let `K` be a finite extension of `ℚ_p` with `d = [K : ℚ_p]`, and `E` a field containing `ℚ_p`
with a Hausdorff topology making it a topological ring and a topological `ℚ_p`-vector space, for
instance a finite extension of `ℚ_p`. The homomorphisms `Kˣ → E`, written `Additive Kˣ →+ E`, are
the *additive characters* of `Kˣ` (in Ding's terminology; they are not Mathlib's `AddChar`). This
file computes the dimensions of the space `Hom(Kˣ, E)` of continuous ones and of its subspace
`Hom_sm(Kˣ, E)` of smooth, that is locally constant, ones:

```text
dim_E Hom_sm(Kˣ, E) = 1,        dim_E Hom(Kˣ, E) = 1 + d.
```

The smooth characters vanish on the compact group `U(K,0) = 𝒪[K]ˣ`, since `E` has no nonzero
finite additive subgroups, so they are the multiples of the normalized valuation
`v_K : Kˣ → ℤ ⊆ E` (`TauCeti.locallyConstantAddHom_units_eq_span`). Every continuous character
`ψ` is, near `1`, a `ℚ_p`-linear map applied to the logarithm: on the deep units `U(K,i)` its
restriction is continuous and additive, hence `ℤ_p`-linear, and the logarithm identifies `U(K,i)`
with a `ℤ_p`-lattice of `K`. This defines the **logarithmic derivative**
`TauCeti.addLogDeriv : Hom(Kˣ, E) → Hom_{ℚ_p}(K, E)`, an `E`-linear map, characterized by
`ψ(u) = addLogDeriv ψ (log u)` for `u` near `1` (`TauCeti.addLogDeriv_eq_of_forall`). Its kernel
is the smooth characters (`TauCeti.ker_addLogDeriv`). It is surjective
(`TauCeti.addLogDeriv_surjective`): `E`, a `ℚ`-vector space, is an injective abelian group, so
`L ∘ log` extends from the open subgroup `U(K,i)` to `Kˣ`, and the extension is continuous
because it is so on an open subgroup. Since `Hom_{ℚ_p}(K, E)` has dimension `d` over `E`, the
exact sequence

```text
0 → Hom_sm(Kˣ, E) → Hom(Kˣ, E) → Hom_{ℚ_p}(K, E) → 0
```

gives `dim_E Hom(Kˣ, E) = 1 + d` (`TauCeti.finrank_continuousAddHom_units`). The identity
`ψ(u) = addLogDeriv ψ (log u)` near `1` is what makes a continuous character locally
`ℚ_p`-analytic, so that this space is Ding's `Hom(Kˣ, E)` of locally analytic characters; the
analyticity itself is not formalized here. This is the character space through which Ding
parametrizes the first-order deformations of a rank-one `(φ, Γ)`-module and the additive
characters of a split torus.

## Main definitions

* `TauCeti.valuationAddHom K E`: the normalized valuation `v_K`, as a homomorphism `Kˣ → E`.
* `TauCeti.addLogDeriv`: the logarithmic derivative `Hom(Kˣ, E) →ₗ[E] Hom_{ℚ_p}(K, E)`.

## Main results

* `TauCeti.mem_locallyConstantAddHom_units_iff`: a character is smooth exactly when it vanishes
  on `U(K,0)`.
* `TauCeti.locallyConstantAddHom_units_eq_span`, `TauCeti.finrank_locallyConstantAddHom_units`:
  the smooth characters are the line spanned by `v_K`.
* `TauCeti.exists_forall_unitFiltration_apply_eq`: a continuous character is a `ℚ_p`-linear map
  applied to the logarithm on some `U(K,i)`.
* `TauCeti.addLogDeriv_eq_of_forall`, `TauCeti.ker_addLogDeriv`, `TauCeti.finrank_ker_addLogDeriv`,
  `TauCeti.addLogDeriv_surjective`: the logarithmic derivative, its kernel (a line) and its
  surjectivity.
* `TauCeti.finrank_continuousAddHom_units`: `dim_E Hom(Kˣ, E) = 1 + [K : ℚ_p]`; in particular
  not every continuous character is smooth, even with values in any nonzero `ℚ_p`-vector space
  `E` with continuous `ℚ_p`-scalar multiplication
  (`TauCeti.exists_continuous_not_isLocallyConstant_units`,
  `TauCeti.locallyConstantAddHom_units_lt_continuousAddHom`).
* `TauCeti.finrank_comap_addLogDeriv`: the characters whose logarithmic derivative lies in a
  subspace `V` of `Hom_{ℚ_p}(K, E)` form a space of dimension `1 + dim V`.

## References

* Y. Ding, *p-adic Hodge parameters in the crystabelline representations of `GL_n`*,
  Publ. Math. IHÉS 142 (2025), §2.1 and §2.3.1.
* K. S. Kedlaya, J. Pottharst and L. Xiao, *Cohomology of arithmetic families of
  `(φ, Γ)`-modules*, J. Amer. Math. Soc. 27 (2014), §6.1.
-/

public section

noncomputable section

open Module ValuativeRel IsNonarchimedeanLocalField NormedSpace Topology

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-! ### Smooth characters -/

section Smooth

section AddGroupWithOne

variable (E : Type*) [AddGroupWithOne E]

/-- The normalized valuation `v_K : Kˣ → ℤ`, with values in `E`, as an additive character. -/
def valuationAddHom : Additive Kˣ →+ E :=
  (Int.castAddHom E).comp (MonoidHom.toAdditiveLeft (normalizedValuation K))

variable {K E}

@[simp]
theorem valuationAddHom_apply (x : Kˣ) :
    valuationAddHom K E (Additive.ofMul x) = ((normalizedValuation K x).toAdd : E) :=
  (rfl)

/-- The normalized valuation takes the value `1` at a uniformizer. -/
theorem valuationAddHom_apply_of_isUniformizer {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) :
    valuationAddHom K E (Additive.ofMul ϖ) = 1 := by
  rw [valuationAddHom_apply, (isUniformizer_def ϖ).1 hϖ, toAdd_ofAdd, Int.cast_one]

variable (K E) in
/-- The normalized valuation is a nonzero character. -/
theorem valuationAddHom_ne_zero [NeZero (1 : E)] : valuationAddHom K E ≠ 0 := fun h ↦ by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer K
  simpa [valuationAddHom_apply_of_isUniformizer hϖ] using
    DFunLike.congr_fun h (Additive.ofMul ϖ)

end AddGroupWithOne

section Ring

variable {K} {E : Type*} [Ring E]

variable (K E) in
/-- The normalized valuation is a smooth character. -/
theorem valuationAddHom_mem_locallyConstantAddHom :
    valuationAddHom K E ∈ locallyConstantAddHom (Additive Kˣ) E E :=
  mem_locallyConstantAddHom.2
    ((IsLocallyConstant.iff_continuous _ |>.2 (continuous_normalizedValuation K)).comp _)

/-- A character vanishing on `U(K,0)` is the multiple of `v_K` by its value at a uniformizer:
`ψ(x) = v_K(x) ψ(ϖ)`. This is the additive form of
`TauCeti.apply_eq_unramifiedCharacter_of_isUniformizer`. -/
theorem eq_smul_valuationAddHom {ψ : Additive Kˣ →+ E}
    (hψ : ∀ u ∈ unitFiltration K 0, ψ (Additive.ofMul u) = 0) {ϖ : Kˣ}
    (hϖ : IsUniformizer K ϖ) : ψ = ψ (Additive.ofMul ϖ) • valuationAddHom K E := by
  refine AddMonoidHom.ext fun x ↦ ?_
  -- The multiplicative statement needs some topology on `Multiplicative E`; any one will do.
  let : TopologicalSpace (Multiplicative E) := ⊥
  have h := apply_eq_unramifiedCharacter_of_isUniformizer
    (δ := MonoidHom.toAdditiveLeft.symm ψ) (fun u hu ↦ by
      simp [hψ u ((mem_unitFiltration_zero u).2 hu)]) hϖ x.toMul
  rw [unramifiedCharacter_apply] at h
  rw [AddMonoidHom.smul_apply, ← ofMul_toMul x, valuationAddHom_apply, smul_eq_mul]
  simpa [zsmul_eq_mul, Int.cast_comm] using congrArg Multiplicative.toAdd h

end Ring

variable {K} {E : Type*} [Field E] [CharZero E]

/-- A smooth character vanishes on the compact group `U(K,0)`: its values there form a finite
additive subgroup of `E`, which is trivial in characteristic zero. -/
theorem apply_eq_zero_of_mem_locallyConstantAddHom_units_of_mem_unitFiltration_zero
    {ψ : Additive Kˣ →+ E} (hψ : ψ ∈ locallyConstantAddHom (Additive Kˣ) E E) {u : Kˣ}
    (hu : u ∈ unitFiltration K 0) :
    ψ (Additive.ofMul u) = 0 := by
  let φ : Additive (unitFiltration K 0) →+ E :=
    ψ.comp (MonoidHom.toAdditive (unitFiltration K 0).subtype)
  have hφ : IsLocallyConstant φ :=
    (mem_locallyConstantAddHom.1 hψ).comp_continuous continuous_subtypeVal
  have : Finite φ.range := hφ.range_finite.to_subtype
  obtain ⟨n, hn, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1
    (isOfFinAddOrder_of_finite (⟨_, Additive.ofMul ⟨u, hu⟩, rfl⟩ : φ.range))
  have h : n • φ (Additive.ofMul ⟨u, hu⟩) = 0 := congrArg Subtype.val h
  exact (smul_eq_zero.1 h).resolve_left hn.ne'

/-- A character is smooth exactly when it vanishes on `U(K,0)`. -/
theorem mem_locallyConstantAddHom_units_iff {ψ : Additive Kˣ →+ E} :
    ψ ∈ locallyConstantAddHom (Additive Kˣ) E E ↔
      ∀ u ∈ unitFiltration K 0, ψ (Additive.ofMul u) = 0 := by
  refine ⟨fun hψ _ ↦
    apply_eq_zero_of_mem_locallyConstantAddHom_units_of_mem_unitFiltration_zero hψ, fun hψ ↦ ?_⟩
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer K
  rw [eq_smul_valuationAddHom hψ hϖ]
  exact Submodule.smul_mem _ _ (valuationAddHom_mem_locallyConstantAddHom K E)

variable (K E) in
/-- The smooth characters of `Kˣ` are the multiples of the normalized valuation. -/
theorem locallyConstantAddHom_units_eq_span :
    locallyConstantAddHom (Additive Kˣ) E E = E ∙ valuationAddHom K E := by
  refine le_antisymm (fun ψ hψ ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
    (valuationAddHom_mem_locallyConstantAddHom K E))
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer K
  rw [eq_smul_valuationAddHom (mem_locallyConstantAddHom_units_iff.1 hψ) hϖ]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

variable (K E) in
/-- The smooth characters of `Kˣ` form a line. -/
theorem finrank_locallyConstantAddHom_units :
    finrank E (locallyConstantAddHom (Additive Kˣ) E E) = 1 := by
  rw [locallyConstantAddHom_units_eq_span, finrank_span_singleton (valuationAddHom_ne_zero K E)]

end Smooth

/-! ### Continuous characters and their logarithmic derivative -/

section Continuous

variable [FinitePadicExtension K p]
  (E : Type*) [Field E] [Algebra ℚ_[p] E] [TopologicalSpace E] [IsTopologicalRing E]
  [ContinuousSMul ℚ_[p] E] [T2Space E]

variable (p) in
include p in
omit [TopologicalSpace E] [IsTopologicalRing E] [ContinuousSMul ℚ_[p] E] [T2Space E] in
/-- A `ℚ_p`-algebra has characteristic zero. -/
private theorem charZero_of_algebra_padic : CharZero E :=
  charZero_of_injective_algebraMap (algebraMap ℚ_[p] E).injective

variable {K E}

omit [IsTopologicalRing E] in
/-- **Continuous characters are logarithmically linear.** A continuous character `ψ : Kˣ → E` is,
on some step `U(K,i)` of the unit filtration, a `ℚ_p`-linear map applied to the logarithm. -/
theorem exists_forall_unitFiltration_apply_eq {ψ : Additive Kˣ →+ E} (hψ : Continuous ψ) :
    ∃ L : K →ₗ[ℚ_[p]] E, ∃ i, ∀ u ∈ unitFiltration K i,
      ψ (Additive.ofMul u) = L (log (u : K)) := by
  set i := absoluteRamificationIndex K p + 1
  have hi : absoluteRamificationIndex K p < (p - 1) * i :=
    absoluteRamificationIndex_lt_sub_one_mul_succ K p
  let φ : Additive (unitFiltration K i) →+ E :=
    ψ.comp (MonoidHom.toAdditive (unitFiltration K i).subtype)
  have hφ : Continuous φ := hψ.comp continuous_subtypeVal
  -- `ℤ_p` acts on `E` through `ℚ_p`, so the continuous `φ` is `ℤ_p`-linear.
  let := deepUnitPadicIntModule K p hi
  have := continuousSMul_deepUnitPadicInt hi
  let : Module ℤ_[p] E := Module.compHom E (algebraMap ℤ_[p] ℚ_[p])
  have : IsScalarTower ℤ_[p] ℚ_[p] E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  obtain ⟨L, hL⟩ := exists_linearMap_comp_deepLog hi φ (map_padicInt_smul φ hφ)
  refine ⟨L, i, fun u hu ↦ ?_⟩
  simpa [φ] using (hL (Additive.ofMul ⟨u, hu⟩)).symm

omit [TopologicalSpace E] [IsTopologicalRing E] [ContinuousSMul ℚ_[p] E] [T2Space E] in
/-- **Uniqueness of the logarithmic linearization.** If a character is `L ∘ log` on one step of
the unit filtration and `L' ∘ log` on another, then `L = L'`: the logarithms of deep units span
`K` over `ℚ_p`. -/
theorem linearMap_eq_of_forall_unitFiltration {ψ : Additive Kˣ →+ E} {L L' : K →ₗ[ℚ_[p]] E}
    {i j : ℕ} (h : ∀ u ∈ unitFiltration K i, ψ (Additive.ofMul u) = L (log (u : K)))
    (h' : ∀ u ∈ unitFiltration K j, ψ (Additive.ofMul u) = L' (log (u : K))) : L = L' := by
  ext z
  obtain ⟨u, hu, c, hc, hlog⟩ := exists_mem_unitFiltration_log_eq_smul p (max i j) z
  have h₁ := h u (unitFiltration_antitone (le_max_left _ _) hu)
  have h₂ := h' u (unitFiltration_antitone (le_max_right _ _) hu)
  rw [hlog, map_smul, Algebra.smul_def] at h₁ h₂
  exact mul_left_cancel₀ ((map_ne_zero _).2 hc) (h₁.symm.trans h₂)

/-- A continuous character, as an element of `continuousAddHom`, is logarithmically linear. -/
private theorem exists_linearization (ψ : continuousAddHom (Additive Kˣ) E E) :
    ∃ L : K →ₗ[ℚ_[p]] E, ∃ i, ∀ u ∈ unitFiltration K i,
      (ψ : Additive Kˣ →+ E) (Additive.ofMul u) = L (log (u : K)) :=
  exists_forall_unitFiltration_apply_eq (mem_continuousAddHom.1 ψ.property)

variable (p K E) in
/-- The **logarithmic derivative** of continuous additive characters: the `E`-linear map sending a
continuous `ψ : Kˣ → E` to the unique `ℚ_p`-linear map `L : K → E` with `ψ(u) = L(log u)` for `u`
near `1`. -/
def addLogDeriv : continuousAddHom (Additive Kˣ) E E →ₗ[E] K →ₗ[ℚ_[p]] E where
  toFun ψ := (exists_linearization (p := p) ψ).choose
  map_add' ψ φ := by
    obtain ⟨i, hi⟩ := (exists_linearization (p := p) ψ).choose_spec
    obtain ⟨j, hj⟩ := (exists_linearization (p := p) φ).choose_spec
    obtain ⟨k, hk⟩ := (exists_linearization (p := p) (ψ + φ)).choose_spec
    refine linearMap_eq_of_forall_unitFiltration (p := p) hk (j := max i j) fun u hu ↦ ?_
    rw [Submodule.coe_add, add_apply, LinearMap.add_apply,
      hi u (unitFiltration_antitone (le_max_left _ _) hu),
      hj u (unitFiltration_antitone (le_max_right _ _) hu)]
  map_smul' c ψ := by
    obtain ⟨i, hi⟩ := (exists_linearization (p := p) ψ).choose_spec
    obtain ⟨k, hk⟩ := (exists_linearization (p := p) (c • ψ)).choose_spec
    refine linearMap_eq_of_forall_unitFiltration (p := p) hk (j := i) fun u hu ↦ ?_
    rw [Submodule.coe_smul, AddMonoidHom.smul_apply, RingHom.id_apply, LinearMap.smul_apply,
      hi u hu]

/-- The logarithmic derivative linearizes the character near `1`. -/
theorem exists_forall_unitFiltration_apply_eq_addLogDeriv
    (ψ : continuousAddHom (Additive Kˣ) E E) :
    ∃ i, ∀ u ∈ unitFiltration K i,
      (ψ : Additive Kˣ →+ E) (Additive.ofMul u) = addLogDeriv p K E ψ (log (u : K)) :=
  (exists_linearization (p := p) ψ).choose_spec

/-- **Characterization of the logarithmic derivative.** If `ψ(u) = L(log u)` on some step of the
unit filtration, then `L` is the logarithmic derivative of `ψ`. -/
theorem addLogDeriv_eq_of_forall {ψ : continuousAddHom (Additive Kˣ) E E} {L : K →ₗ[ℚ_[p]] E}
    {i : ℕ} (h : ∀ u ∈ unitFiltration K i,
      (ψ : Additive Kˣ →+ E) (Additive.ofMul u) = L (log (u : K))) :
    addLogDeriv p K E ψ = L :=
  have ⟨_, hj⟩ := exists_forall_unitFiltration_apply_eq_addLogDeriv ψ
  linearMap_eq_of_forall_unitFiltration (p := p) hj h

variable (K E) in
/-- The kernel of the logarithmic derivative is the space of smooth characters. -/
theorem ker_addLogDeriv :
    LinearMap.ker (addLogDeriv p K E) =
      (locallyConstantAddHom (Additive Kˣ) E E).comap (continuousAddHom (Additive Kˣ) E E).subtype
    := by
  have := charZero_of_algebra_padic p E
  ext ψ
  rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply,
    mem_locallyConstantAddHom_units_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ addLogDeriv_eq_of_forall (p := p) (i := 0) fun u hu ↦ by
    rw [h u hu, LinearMap.zero_apply]⟩
  obtain ⟨i, hi⟩ := exists_forall_unitFiltration_apply_eq_addLogDeriv (p := p) ψ
  simp only [h, LinearMap.zero_apply] at hi
  -- `ψ` vanishes on the open subgroup `U(K,i)`, so it is smooth.
  have hker : IsOpen ((ψ : Additive Kˣ →+ E).ker : Set (Additive Kˣ)) :=
    AddSubgroup.isOpen_mono (H₁ := (unitFiltration K i).toAddSubgroup)
      (fun x hx ↦ hi x.toMul hx) (isOpen_unitFiltration i)
  exact mem_locallyConstantAddHom_units_iff.1
    (mem_locallyConstantAddHom.2 ((ψ : Additive Kˣ →+ E).isLocallyConstant_of_isOpen_ker hker))

variable (K E) in
/-- The smooth characters, the kernel of the logarithmic derivative, form a line. -/
theorem finrank_ker_addLogDeriv : finrank E (LinearMap.ker (addLogDeriv p K E)) = 1 := by
  have := charZero_of_algebra_padic p E
  rw [ker_addLogDeriv, (Submodule.comapSubtypeEquivOfLe
    (locallyConstantAddHom_le_continuousAddHom _ _ _)).finrank_eq,
    finrank_locallyConstantAddHom_units]

variable (K E) in
/-- **Surjectivity of the logarithmic derivative.** Every `ℚ_p`-linear map `L : K → E` is the
logarithmic derivative of a continuous character: `L ∘ log` on a deep step `U(K,i)` extends to
`Kˣ` because `E` is divisible, and the extension is continuous because `U(K,i)` is open. -/
theorem addLogDeriv_surjective : Function.Surjective (addLogDeriv p K E) := by
  intro L
  have := charZero_of_algebra_padic p E
  set i := absoluteRamificationIndex K p + 1
  have hi : absoluteRamificationIndex K p < (p - 1) * i :=
    absoluteRamificationIndex_lt_sub_one_mul_succ K p
  let f : Additive (unitFiltration K i) →+ E := L.toAddMonoidHom.comp (deepLog hi)
  let ι : Additive (unitFiltration K i) →+ Additive Kˣ :=
    MonoidHom.toAdditive (unitFiltration K i).subtype
  have hι : Function.Injective ι := Subtype.val_injective
  obtain ⟨g, hg⟩ := (Module.Baer.of_isDivisibleBy E).extension_property_addMonoidHom ι hι f
  have hgf (u : Additive (unitFiltration K i)) : g (ι u) = f u := DFunLike.congr_fun hg u
  -- `g` agrees with the continuous map `f` on the open subgroup `U(K,i)`.
  have hf : Continuous f := L.continuous_of_finiteDimensional.comp (continuous_deepLog hi)
  have hιo : IsOpenEmbedding ι := (isOpen_unitFiltration i).isOpenEmbedding_subtypeVal
  have hg0 : ContinuousAt g 0 := by
    rw [← map_zero ι, ← hιo.continuousAt_iff]
    exact (hf.congr fun u ↦ (hgf u).symm).continuousAt
  refine ⟨⟨g, mem_continuousAddHom.2 (continuous_of_continuousAt_zero g hg0)⟩,
    addLogDeriv_eq_of_forall (p := p) (i := i) fun u hu ↦ ?_⟩
  simpa [f, ι] using hgf (Additive.ofMul ⟨u, hu⟩)

variable (p K E) in
/-- The continuous characters of `Kˣ` form a space of dimension `1 + [K : ℚ_p]` over `E`. -/
theorem rank_continuousAddHom_units :
    Module.rank E (continuousAddHom (Additive Kˣ) E E) = 1 + finrank ℚ_[p] K := by
  have := charZero_of_algebra_padic p E
  have : Module.Finite E (locallyConstantAddHom (Additive Kˣ) E E) :=
    Module.finite_of_finrank_eq_succ (finrank_locallyConstantAddHom_units K E)
  -- The kernel is the smooth line and the image is all of `Hom_{ℚ_p}(K, E)`.
  have h := rank_quotient_add_rank_of_divisionRing (LinearMap.ker (addLogDeriv p K E))
  rw [((addLogDeriv p K E).quotKerEquivOfSurjective (addLogDeriv_surjective K E)).rank_eq,
    Module.rank_linearMap_self, ker_addLogDeriv,
    (Submodule.comapSubtypeEquivOfLe (locallyConstantAddHom_le_continuousAddHom _ _ _)).rank_eq,
    ← Module.finrank_eq_rank ℚ_[p] K, ← Module.finrank_eq_rank E,
    finrank_locallyConstantAddHom_units] at h
  rw [← h, Cardinal.lift_natCast, Nat.cast_one, add_comm]

variable (p K E) in
include p in
/-- The continuous characters of `Kˣ` form a finite-dimensional space over `E`. -/
theorem finite_continuousAddHom_units : Module.Finite E (continuousAddHom (Additive Kˣ) E E) :=
  Module.rank_lt_aleph0_iff.1 <| by
    rw [rank_continuousAddHom_units p K E]
    exact Cardinal.add_lt_aleph0 Cardinal.one_lt_aleph0 Cardinal.natCast_lt_aleph0

variable (p K E) in
/-- The continuous characters of `Kˣ` form a space of dimension `1 + [K : ℚ_p]` over `E`. -/
theorem finrank_continuousAddHom_units :
    finrank E (continuousAddHom (Additive Kˣ) E E) = 1 + finrank ℚ_[p] K :=
  Module.finrank_eq_of_rank_eq (by rw [rank_continuousAddHom_units p K E]; norm_cast)

variable (p K) in
/-- The continuous characters of `Kˣ` whose logarithmic derivative lies in a subspace `V` of
`Hom_{ℚ_p}(K, E)` form a space of dimension `1 + dim V`: the smooth line together with a lift of
`V`. -/
theorem finrank_comap_addLogDeriv (V : Submodule E (K →ₗ[ℚ_[p]] E)) :
    finrank E (V.comap (addLogDeriv p K E)) = 1 + finrank E V := by
  have := finite_continuousAddHom_units p K E
  rw [LinearMap.finrank_comap_of_surjective (addLogDeriv_surjective K E),
    finrank_ker_addLogDeriv, add_comm]

end Continuous

section NotSmooth

variable [FinitePadicExtension K p] (E : Type*) [AddCommGroup E] [Nontrivial E] [Module ℚ_[p] E]
  [TopologicalSpace E] [ContinuousSMul ℚ_[p] E]

variable (p) in
include p in
/-- **Not every continuous character of `Kˣ` is smooth.** For every nonzero `ℚ_p`-vector space `E`
with a topology making the `ℚ_p`-scalar multiplication continuous, some continuous additive
character `Kˣ → E` is not smooth, that is, not locally constant. -/
theorem exists_continuous_not_isLocallyConstant_units :
    ∃ ψ : Additive Kˣ →+ E, Continuous ψ ∧ ¬IsLocallyConstant ψ := by
  -- The smooth line is a proper subspace of the `(1 + [K : ℚ_p])`-dimensional space of continuous
  -- `ℚ_p`-valued characters, so some continuous `ℚ_p`-valued character is not locally constant;
  -- composing it with the injection `a ↦ a • v` for some nonzero `v ∈ E` keeps it so.
  have hlt : locallyConstantAddHom (Additive Kˣ) ℚ_[p] ℚ_[p] <
      continuousAddHom (Additive Kˣ) ℚ_[p] ℚ_[p] := by
    refine lt_of_le_of_ne (locallyConstantAddHom_le_continuousAddHom _ _ _) fun h ↦ ?_
    have hK : 0 < finrank ℚ_[p] K := finrank_pos
    have h' := finrank_continuousAddHom_units p K ℚ_[p]
    rw [← h, finrank_locallyConstantAddHom_units] at h'
    omega
  obtain ⟨ψ, hψ, hψ'⟩ := exists_mem_notMem_of_lt hlt
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨(LinearMap.toSpanSingleton ℚ_[p] E v).toAddMonoidHom.comp ψ,
    (continuous_id.smul continuous_const).comp (mem_continuousAddHom.1 hψ), fun h ↦
      hψ' (mem_locallyConstantAddHom.2 (h.desc (g := (· • v)) _ (smul_left_injective ℚ_[p] hv)))⟩

variable (p) in
include p in
/-- The smooth characters of `Kˣ` form a proper `R`-submodule of the continuous ones. -/
theorem locallyConstantAddHom_units_lt_continuousAddHom (R : Type*) [Semiring R] [Module R E]
    [ContinuousAdd E] [ContinuousConstSMul R E] :
    locallyConstantAddHom (Additive Kˣ) R E < continuousAddHom (Additive Kˣ) R E :=
  let ⟨ψ, hψ, hψ'⟩ := exists_continuous_not_isLocallyConstant_units p K E
  lt_iff_le_and_exists_mem_notMem.2 ⟨locallyConstantAddHom_le_continuousAddHom _ _ _, ψ,
    mem_continuousAddHom.2 hψ, fun h ↦ hψ' (mem_locallyConstantAddHom.1 h)⟩

end NotSmooth

end TauCeti
