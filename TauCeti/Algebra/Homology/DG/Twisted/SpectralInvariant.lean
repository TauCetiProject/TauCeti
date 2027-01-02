/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Coefficients
public import TauCeti.Algebra.Homology.DG.Twisted.Invertible
public import TauCeti.Algebra.Homology.DG.Twisted.Restrict
public import TauCeti.Algebra.Homology.SpectralInvariant
import TauCeti.LinearAlgebra.LinearMap.Range

/-!
# Spectral invariants of action-filtered twisted complexes

Let `m` be a twisting cocycle on a finite set `P` of generators with coefficients in a DG module
`M`, and let `act : P → ℝ` be an action on the generators. A chain of total degree `n` of the
twisted complex `M ⊗ ⟨P⟩` is a family of coefficients indexed by `P`. The chains supported on
the generator `x` form a submodule (`TauCeti.TwistingCocycle.generatorSubmodule`), and the
chains supported on the generators of action `< a` are their action filtration
`TauCeti.actionFiltration` (`TauCeti.TwistingCocycle.mem_actionFiltration_generatorSubmodule_iff`).
The induced filtration of the homology
(`TauCeti.TwistingCocycle.actionHomologyFiltration`) consists of the classes represented by a
cycle supported on the generators of action `< a`, and the spectral invariant
`ρ(σ) = TauCeti.spectralInvariant (m.actionHomologyFiltration hM act n) σ` of a class `σ` is the
infimum of the levels `a` at which it is so represented. For the Floer complex of a Hamiltonian
with DG coefficients, the generators are the periodic orbits with their actions, and these are
the spectral invariants of Floer homology with DG coefficients.

* **Sublevel complexes.** If the twisted differential does not raise the action, `m x y = 0`
  whenever `act x < act y`, the generators of action `< a` span a subcomplex, and the classes of
  level `a` are the image of its homology
  (`TauCeti.TwistingCocycle.actionHomologyFiltration_eq_range_homologyMap`). So
  `ρ(σ) = inf {a | σ ∈ im (H(m|_{act < a}) → H(m))}`. Equivalently they are the classes that vanish
  in the quotient complex of the generators of action `≥ a`
  (`TauCeti.TwistingCocycle.actionHomologyFiltration_eq_ker_homologyMap`).
* **Continuation maps.** A continuation cocycle `ν` which raises the action by at most `δ`,
  `ν x y = 0` whenever `actP x + δ < actQ y`, carries the chains of level `a` to chains of level
  `a + δ` (`TauCeti.ContinuationCocycle.map_actionFiltration_generatorSubmodule_le`), so its
  continuation map carries the classes of level `a` to classes of level `a + δ`
  (`TauCeti.ContinuationCocycle.map_actionHomologyFiltration_le`) and raises spectral invariants
  by at most `δ`
  (`TauCeti.ContinuationCocycle.spectralInvariant_homologyMap_continuationHom_le`). For `δ = 0`
  it preserves the level of each class
  (`TauCeti.ContinuationCocycle.map_actionHomologyFiltration_le_of_nonincreasing`) and spectral
  invariants do not increase along it. If `ν` has an inverse up to homotopy that lowers the action
  by at least `δ`, its continuation map carries the level `a` onto the level `a + δ`
  (`TauCeti.ContinuationCocycle.map_actionHomologyFiltration_eq_of_homotopy_refl`) and
  raises every spectral invariant by exactly `δ`
  (`TauCeti.ContinuationCocycle.spectralInvariant_homologyMap_continuationHom_eq_of_homotopy_refl`).
* **Coefficients.** A morphism of the coefficients preserves the level of each class. If it is a
  quasi-isomorphism and the twisted differential does not raise the action, the isomorphism that it
  induces on homology carries each level onto the same level
  (`TauCeti.TwistingCocycle.map_actionHomologyFiltration_twistedCochainComplexMap_eq`) and
  preserves spectral invariants
  (`TauCeti.TwistingCocycle.spectralInvariant_homologyMap_twistedCochainComplexMap_eq`).
* **Bijections of the generators.** If a bijection of the generators that preserves the grading and
  the entries of the twisting cocycles lowers every action by `δ`, the isomorphism of twisted
  complexes that it defines carries the classes of level `a` onto the classes of level `a - δ`
  (`TauCeti.TwistingCocycle.map_actionHomologyFiltration_twistedCochainComplexIsoOfEquiv`) and
  lowers every spectral invariant by `δ`
  (`TauCeti.TwistingCocycle.spectralInvariant_homologyMap_twistedCochainComplexIsoOfEquiv`).
* **Spectrality.** The spectral invariant of every nonzero class is the action of a generator
  (`TauCeti.TwistingCocycle.exists_spectralInvariant_actionHomologyFiltration_eq`). In particular
  it is finite. The filtration is zero at a level below every action, and it jumps only at actions
  (`TauCeti.TwistingCocycle.actionHomologyFiltration_eq_of_forall_notMem_Ico`).

Except for sublevel complexes and quasi-isomorphisms of the coefficients, these statements hold for
any action, whether or not the twisted differential lowers it: they concern the classes represented
by cycles supported below each level. The differential condition is what identifies these classes
with the image of the homology of the sublevel subcomplexes in the homology of the twisted complex.
That image can be smaller than the homology of the subcomplex, since a class can become a boundary
at a higher action.

## Main definitions

* `TauCeti.TwistingCocycle.generatorSubmodule`: the chains of the twisted complex supported on one
  generator.
* `TauCeti.TwistingCocycle.actionHomologyFiltration`: the action filtration of the homology of
  the twisted complex.

## Main results

* `TauCeti.TwistingCocycle.actionHomologyFiltration_eq_range_homologyMap`: the classes of level `a`
  come from the subcomplex of the generators of action `< a`.
* `TauCeti.ContinuationCocycle.spectralInvariant_homologyMap_continuationHom_le`: continuation maps
  raising the action by at most `δ` raise spectral invariants by at most `δ`.
* `TauCeti.TwistingCocycle.map_actionHomologyFiltration_twistedCochainComplexMap_eq`: a
  quasi-isomorphism of the coefficients identifies the action filtrations.
* `TauCeti.TwistingCocycle.map_actionHomologyFiltration_twistedCochainComplexIsoOfEquiv`: a
  bijection of the generators lowering every action by `δ` shifts the action filtration by `-δ`.
* `TauCeti.TwistingCocycle.exists_spectralInvariant_actionHomologyFiltration_eq`: spectrality.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §5.1, Proposition 5.8.
* M. Usher, *Spectral numbers in Floer theories*, Compositio Math. 144 (2008), 1581–1592.
-/

public section

open CategoryTheory

namespace TauCeti

universe uR uA uM uP

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  {P Q : Type uP} {ind : P → ℤ} {indQ : Q → ℤ} [Fintype P] [Fintype Q]
  [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}
  (hM : IsDGRightModule h ℳ dM)

namespace TwistingCocycle

variable (m : TwistingCocycle 𝒜 d P ind)

/-! ### Chains supported on generators -/

/-- The chains of total degree `n` of the twisted complex `M ⊗ ⟨P⟩` **supported on the generator
`x`**: those whose coefficient vanishes at every other generator. -/
noncomputable def generatorSubmodule (n : ℤ) (x : P) :
    Submodule R ((m.twistedCochainComplex dM hM).X n) :=
  (Submodule.pi {x}ᶜ fun _ ↦ ⊥).comap ((twistedTotalGrading ℳ ind n).subtype ∘ₗ
    (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n).toLinearMap)

variable {m hM}

/-- A chain is supported on the generator `x` exactly when its coefficients at the other
generators vanish. -/
@[simp]
theorem mem_generatorSubmodule_iff {n : ℤ} {x : P} {f : (m.twistedCochainComplex dM hM).X n} :
    f ∈ m.generatorSubmodule hM n x ↔
      ∀ y, y ≠ x → (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n f : P → M) y = 0 := by
  simp [generatorSubmodule, Submodule.mem_pi]

variable (m hM) in
/-- **Every chain is the sum of its components at the generators**: a family of chains, the one
at `x` supported on `x` and vanishing when the coefficient of the chain at `x` vanishes. -/
theorem exists_sum_generatorSubmodule (n : ℤ) (f : (m.twistedCochainComplex dM hM).X n) :
    ∃ g : P → (m.twistedCochainComplex dM hM).X n, (∀ x, g x ∈ m.generatorSubmodule hM n x) ∧
      (∀ x, (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n f : P → M) x = 0 →
        g x = 0) ∧ f = ∑ x, g x := by
  classical
  set e := twistedCochainComplexXEquiv m.mem_graded m.twisting hM n
  -- The component of `f` at `x` has the coefficient of `f` at `x`, and vanishes elsewhere.
  have hmem : ∀ x, Pi.single x ((e f : P → M) x) ∈ twistedTotalGrading ℳ ind n := fun x ↦
    mem_twistedTotalGrading_iff.2 fun y ↦ by
      rcases eq_or_ne y x with rfl | hyx
      · simpa using mem_twistedTotalGrading_iff.1 (e f).property y
      · simp [Pi.single_eq_of_ne hyx]
  refine ⟨fun x ↦ e.symm ⟨_, hmem x⟩, fun x ↦ mem_generatorSubmodule_iff.2 fun y hyx ↦ ?_,
    fun x hx ↦ ?_, e.injective <| Subtype.ext ?_⟩
  · simp [e, Pi.single_eq_of_ne hyx]
  · rw [LinearEquiv.symm_apply_eq, map_zero]
    ext y
    simp [Pi.single_apply, hx]
  · simp only [map_sum, LinearEquiv.apply_symm_apply, Submodule.coe_sum]
    exact (Finset.univ_sum_single (e f : P → M)).symm

/-- **The chains of level `a` of the action filtration** are those supported on the generators of
action `< a`: their coefficients vanish at the generators of action `≥ a`. -/
theorem mem_actionFiltration_generatorSubmodule_iff {act : P → ℝ} {n : ℤ} {a : ℝ}
    {f : (m.twistedCochainComplex dM hM).X n} :
    f ∈ actionFiltration (m.generatorSubmodule hM n) act a ↔
      ∀ y, a ≤ act y →
        (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n f : P → M) y = 0 := by
  set e := twistedCochainComplexXEquiv m.mem_graded m.twisting hM n
  -- The chains supported below `a`, as a submodule.
  let W : Submodule R ((m.twistedCochainComplex dM hM).X n) :=
    (Submodule.pi {y | a ≤ act y} fun _ ↦ ⊥).comap
      ((twistedTotalGrading ℳ ind n).subtype ∘ₗ e.toLinearMap)
  have hW : ∀ g, g ∈ W ↔ ∀ y, a ≤ act y → (e g : P → M) y = 0 := fun g ↦ by
    simp [W, Submodule.mem_pi]
  refine ⟨fun hf ↦ (hW f).1 ((actionFiltration_le_iff _ act).2 (fun x hx g hg ↦ (hW g).2
    fun y hy ↦ mem_generatorSubmodule_iff.1 hg y (by rintro rfl; linarith)) hf), fun hf ↦ ?_⟩
  obtain ⟨g, hg, hg0, rfl⟩ := m.exists_sum_generatorSubmodule hM n f
  refine Submodule.sum_mem _ fun x _ ↦ ?_
  by_cases hx : act x < a
  · exact le_actionFiltration _ act hx (hg x)
  · rw [hg0 x (hf x (not_lt.1 hx))]
    exact zero_mem _

variable (m hM) in
/-- Every chain is a sum of chains supported on single generators. -/
theorem iSup_generatorSubmodule_eq_top (n : ℤ) : ⨆ x, m.generatorSubmodule hM n x = ⊤ := by
  refine eq_top_iff.2 fun f _ ↦ ?_
  obtain ⟨g, hg, -, rfl⟩ := m.exists_sum_generatorSubmodule hM n f
  exact Submodule.sum_mem _ fun x _ ↦ Submodule.mem_iSup_of_mem x (hg x)

/-! ### The action filtration of the homology -/

variable (m hM) in
/-- The **action filtration of the homology** of the twisted complex: the classes of degree `n`
represented by a cycle supported on the generators of action `< a`. -/
noncomputable def actionHomologyFiltration (act : P → ℝ) (n : ℤ) (a : ℝ) :
    Submodule R ((m.twistedCochainComplex dM hM).homology n) :=
  (m.twistedCochainComplex dM hM).moduleCatHomologyImage n
    (actionFiltration (m.generatorSubmodule hM n) act a)

/-- The action filtration of the homology is the classes represented in the action filtration of
the chains. -/
theorem actionHomologyFiltration_def {act : P → ℝ} {n : ℤ} {a : ℝ} :
    m.actionHomologyFiltration hM act n a =
      (m.twistedCochainComplex dM hM).moduleCatHomologyImage n
        (actionFiltration (m.generatorSubmodule hM n) act a) := by
  rw [actionHomologyFiltration]

/-- A class lies in the level `a` of the action filtration exactly when it is represented by a
cycle supported on the generators of action `< a`. -/
theorem mem_actionHomologyFiltration_iff {act : P → ℝ} {n : ℤ} {a : ℝ}
    {σ : (m.twistedCochainComplex dM hM).homology n} :
    σ ∈ m.actionHomologyFiltration hM act n a ↔
      ∃ z : (m.twistedCochainComplex dM hM).cycles n,
        (∀ y, a ≤ act y → (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n
          ((m.twistedCochainComplex dM hM).iCycles n z) : P → M) y = 0) ∧
        (m.twistedCochainComplex dM hM).homologyπ n z = σ := by
  simp only [actionHomologyFiltration_def, HomologicalComplex.mem_moduleCatHomologyImage_iff,
    mem_actionFiltration_generatorSubmodule_iff]

variable (m hM) in
/-- The action filtration of the homology is increasing. -/
theorem actionHomologyFiltration_mono (act : P → ℝ) (n : ℤ) :
    Monotone (m.actionHomologyFiltration hM act n) :=
  ((m.twistedCochainComplex dM hM).moduleCatHomologyImage_mono n).comp
    (actionFiltration_mono _ act)

/-- At a level above every action, every class lies in the action filtration of the homology. -/
theorem actionHomologyFiltration_eq_top {act : P → ℝ} {n : ℤ} {a : ℝ} (ha : ∀ x, act x < a) :
    m.actionHomologyFiltration hM act n a = ⊤ := by
  rw [actionHomologyFiltration_def, actionFiltration_eq_iSup _ _ ha,
    iSup_generatorSubmodule_eq_top, HomologicalComplex.moduleCatHomologyImage_top]

/-- At a level below every action, the action filtration of the homology is zero. -/
theorem actionHomologyFiltration_eq_bot {act : P → ℝ} {n : ℤ} {a : ℝ} (ha : ∀ x, a ≤ act x) :
    m.actionHomologyFiltration hM act n a = ⊥ := by
  rw [actionHomologyFiltration_def, actionFiltration_eq_bot _ _ ha,
    HomologicalComplex.moduleCatHomologyImage_bot]

/-- **The action filtration of the homology jumps only at actions**: two levels with no action
between them, `act x ∉ [a, b)` for every generator `x`, agree. -/
theorem actionHomologyFiltration_eq_of_forall_notMem_Ico {act : P → ℝ} {n : ℤ} {a b : ℝ}
    (hab : a ≤ b) (hact : ∀ x, act x ∉ Set.Ico a b) :
    m.actionHomologyFiltration hM act n a = m.actionHomologyFiltration hM act n b := by
  rw [actionHomologyFiltration_def, actionHomologyFiltration_def,
    actionFiltration_eq_of_forall_notMem_Ico _ _ hab hact]

/-- **Spectrality.** The spectral invariant of a nonzero class of the twisted complex, for the
action filtration, is the action of a generator. -/
theorem exists_spectralInvariant_actionHomologyFiltration_eq (act : P → ℝ) {n : ℤ}
    {σ : (m.twistedCochainComplex dM hM).homology n} (hσ : σ ≠ 0) :
    ∃ x, spectralInvariant (m.actionHomologyFiltration hM act n) σ = act x :=
  exists_spectralInvariant_eq (m.generatorSubmodule hM n) act
    (m.iSup_generatorSubmodule_eq_top hM n) hσ

/-! ### Sublevel subcomplexes -/

section Sublevel

variable [DecidableEq P] {act : P → ℝ} (hm : ∀ x y, act x < act y → m.m x y = 0)
include hm

/-- If the twisted differential does not raise the action, the chains of level `a` are the image
of the subcomplex spanned by the generators of action `< a`. -/
theorem range_ofRestrict_continuationHom_f (n : ℤ) (a : ℝ) :
    LinearMap.range (((ContinuationCocycle.ofRestrict m h.map_one_eq_zero {x | act x < a}
        (m.m_eq_zero_of_mem_setOf_lt hm)).continuationHom hM).f n).hom =
      actionFiltration (m.generatorSubmodule hM n) act a := by
  ext f
  rw [LinearMap.mem_range, mem_actionFiltration_generatorSubmodule_iff]
  constructor
  · rintro ⟨g, rfl⟩ y hy
    rw [ContinuationCocycle.continuationHom_f_apply,
      ContinuationCocycle.continuationMap_ofRestrict_apply]
    simp [not_lt.2 hy]
  · intro hf
    refine m.exists_ofRestrict_continuationHom_f_eq hM {x | act x < a} {x | a ≤ act x}
      (m.m_eq_zero_of_mem_setOf_lt hm) (fun x ↦ by simp only [Set.mem_ofPred_eq, not_lt]) n f ?_
    refine (twistedCochainComplexXEquiv (TwistingCocycle.mem_graded _)
      (TwistingCocycle.twisting _) hM n).injective (Subtype.ext (funext fun y ↦ ?_))
    rw [ContinuationCocycle.continuationHom_f_apply,
      ContinuationCocycle.continuationMap_toRestrict_apply]
    simpa using hf y y.property

/-- **The action filtration through sublevel subcomplexes.** If the twisted differential does not
raise the action, the classes of level `a` are the image of the homology of the subcomplex
spanned by the generators of action `< a`. -/
theorem actionHomologyFiltration_eq_range_homologyMap (n : ℤ) (a : ℝ) :
    m.actionHomologyFiltration hM act n a =
      LinearMap.range (HomologicalComplex.homologyMap
        ((ContinuationCocycle.ofRestrict m h.map_one_eq_zero {x | act x < a}
          (m.m_eq_zero_of_mem_setOf_lt hm)).continuationHom hM) n).hom := by
  rw [actionHomologyFiltration_def, ← range_ofRestrict_continuationHom_f hm n a]
  exact HomologicalComplex.moduleCatHomologyImage_range_eq_range_homologyMap _
    (m.injective_ofRestrict_continuationHom_f hM _ _ _)

/-- **The action filtration through superlevel quotients.** If the twisted differential does not
raise the action, the classes of level `a` are those that vanish in the homology of the quotient
complex of the generators of action `≥ a`. -/
theorem actionHomologyFiltration_eq_ker_homologyMap (n : ℤ) (a : ℝ) :
    m.actionHomologyFiltration hM act n a =
      LinearMap.ker (HomologicalComplex.homologyMap (m.actionShortComplex hm hM a).g n).hom := by
  rw [actionHomologyFiltration_eq_range_homologyMap hm]
  exact ((m.actionShortComplex_shortExact hm hM a).homology_exact₂ n).moduleCat_range_eq_ker

end Sublevel

end TwistingCocycle

/-! ### Continuation maps -/

namespace ContinuationCocycle

variable {mP : TwistingCocycle 𝒜 d P ind} {mQ : TwistingCocycle 𝒜 d Q indQ}
  {actP : P → ℝ} {actQ : Q → ℝ} {δ : ℝ}

/-- **The filtration estimate of a continuation map.** A continuation cocycle which raises the
action by at most `δ`, `ν x y = 0` whenever `actP x + δ < actQ y`, carries the chains supported on
the generators of action `< a` to chains supported on the generators of action `< a + δ`. -/
theorem map_actionFiltration_generatorSubmodule_le (ν : ContinuationCocycle mP mQ)
    (hν : ∀ x y, actP x + δ < actQ y → ν.ν x y = 0) (n : ℤ) (a : ℝ) :
    (actionFiltration (mP.generatorSubmodule hM n) actP a).map ((ν.continuationHom hM).f n).hom ≤
      actionFiltration (mQ.generatorSubmodule hM n) actQ (a + δ) := by
  rintro _ ⟨f, hf, rfl⟩
  rw [SetLike.mem_coe, TwistingCocycle.mem_actionFiltration_generatorSubmodule_iff] at hf
  rw [TwistingCocycle.mem_actionFiltration_generatorSubmodule_iff]
  intro y hy
  rw [continuationHom_f_apply, continuationMap_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hx : a ≤ actP x
  · rw [hf x hx, smul_zero]
  · rw [hν x y (by linarith [not_le.1 hx]), MulOpposite.op_zero, zero_smul]

/-- A continuation cocycle which raises the action by at most `δ`, `ν x y = 0` whenever
`actP x + δ < actQ y`, carries the classes of level `a` of the action filtration of the homology to
classes of level `a + δ`. -/
theorem map_actionHomologyFiltration_le (ν : ContinuationCocycle mP mQ)
    (hν : ∀ x y, actP x + δ < actQ y → ν.ν x y = 0) (n : ℤ) (a : ℝ) :
    (mP.actionHomologyFiltration hM actP n a).map
        (HomologicalComplex.homologyMap (ν.continuationHom hM) n).hom ≤
      mQ.actionHomologyFiltration hM actQ n (a + δ) :=
  HomologicalComplex.map_moduleCatHomologyImage_le _
    (ν.map_actionFiltration_generatorSubmodule_le hM hν n a)

/-- A continuation cocycle which does not raise the action, `ν x y = 0` whenever
`actP x < actQ y`, carries the classes of level `a` of the action filtration of the homology to
classes of level `a`. -/
theorem map_actionHomologyFiltration_le_of_nonincreasing (ν : ContinuationCocycle mP mQ)
    (hν : ∀ x y, actP x < actQ y → ν.ν x y = 0) (n : ℤ) (a : ℝ) :
    (mP.actionHomologyFiltration hM actP n a).map
        (HomologicalComplex.homologyMap (ν.continuationHom hM) n).hom ≤
      mQ.actionHomologyFiltration hM actQ n a := by
  simpa using ν.map_actionHomologyFiltration_le hM (δ := 0)
    (fun x y hxy ↦ hν x y (by simpa using hxy)) n a

/-- **Continuation maps and spectral invariants.** A continuation cocycle which raises the action
by at most `δ`, `ν x y = 0` whenever `actP x + δ < actQ y`, raises the spectral invariants of the
action filtrations by at most `δ`: `ρ(Ψ_ν σ) ≤ ρ(σ) + δ`. -/
theorem spectralInvariant_homologyMap_continuationHom_le (ν : ContinuationCocycle mP mQ)
    (hν : ∀ x y, actP x + δ < actQ y → ν.ν x y = 0) {n : ℤ}
    (σ : (mP.twistedCochainComplex dM hM).homology n) :
    spectralInvariant (mQ.actionHomologyFiltration hM actQ n)
        (HomologicalComplex.homologyMap (ν.continuationHom hM) n σ) ≤
      spectralInvariant (mP.actionHomologyFiltration hM actP n) σ + δ :=
  spectralInvariant_homologyMap_le (ν.continuationHom hM)
    (ν.map_actionFiltration_generatorSubmodule_le hM hν n) σ

/-- **A continuation cocycle with a right inverse up to homotopy, shifting the action in opposite
directions, shifts the action filtration.** Let `ν` raise the action by at most `δ`, `ν x y = 0`
whenever `actP x + δ < actQ y`, and `ν'` lower it by at least `δ`, `ν' y x = 0` whenever
`actQ y < actP x + δ`. If `ν'` followed by `ν` is joined to the Kronecker cocycle by a parametrized
cocycle, the continuation map of `ν` carries the classes of level `a` onto the classes of level
`a + δ`. The parametrized cocycle itself may raise the action. For a strict right inverse, take
`TauCeti.ParametrizedCocycle.ofEq`. -/
theorem map_actionHomologyFiltration_eq_of_homotopy_refl [DecidableEq Q]
    {ν : ContinuationCocycle mP mQ} {ν' : ContinuationCocycle mQ mP}
    (η : ParametrizedCocycle (refl h.map_one_eq_zero mQ) (ν'.comp h ν))
    (hν : ∀ x y, actP x + δ < actQ y → ν.ν x y = 0)
    (hν' : ∀ y x, actQ y < actP x + δ → ν'.ν y x = 0) (n : ℤ) (a : ℝ) :
    (mP.actionHomologyFiltration hM actP n a).map
        (HomologicalComplex.homologyMap (ν.continuationHom hM) n).hom =
      mQ.actionHomologyFiltration hM actQ n (a + δ) := by
  refine le_antisymm (ν.map_actionHomologyFiltration_le hM hν n a) fun σ hσ ↦
    ⟨_, ?_, η.homologyMap_continuationHom_apply_apply hM σ⟩
  have hle := ν'.map_actionHomologyFiltration_le hM (actP := actQ) (actQ := actP) (δ := -δ)
    (fun y x hyx ↦ hν' y x (by linarith)) n (a + δ)
  rw [add_neg_cancel_right] at hle
  exact hle ⟨σ, hσ, rfl⟩

/-- **A continuation cocycle with a left inverse up to homotopy, shifting the action in opposite
directions, shifts spectral invariants.** Let `ν` raise the action by at most `δ` and `ν'` lower
it by at least `δ`, as in
`TauCeti.ContinuationCocycle.map_actionHomologyFiltration_eq_of_homotopy_refl`. If `ν` followed
by `ν'` is joined to the Kronecker cocycle by a parametrized cocycle, which may raise the action,
then `ρ(Ψ_ν σ) = ρ(σ) + δ`. For a strict left inverse, take `TauCeti.ParametrizedCocycle.ofEq`. -/
theorem spectralInvariant_homologyMap_continuationHom_eq_of_homotopy_refl
    [DecidableEq P] {ν : ContinuationCocycle mP mQ} {ν' : ContinuationCocycle mQ mP}
    (η : ParametrizedCocycle (refl h.map_one_eq_zero mP) (ν.comp h ν'))
    (hν : ∀ x y, actP x + δ < actQ y → ν.ν x y = 0)
    (hν' : ∀ y x, actQ y < actP x + δ → ν'.ν y x = 0)
    {n : ℤ} (σ : (mP.twistedCochainComplex dM hM).homology n) :
    spectralInvariant (mQ.actionHomologyFiltration hM actQ n)
        (HomologicalComplex.homologyMap (ν.continuationHom hM) n σ) =
      spectralInvariant (mP.actionHomologyFiltration hM actP n) σ + δ := by
  refine le_antisymm (ν.spectralInvariant_homologyMap_continuationHom_le hM hν σ) ?_
  rw [← spectralInvariant_comp_sub_right]
  refine spectralInvariant_le_of_imp fun a hσ ↦ ?_
  rw [← η.homologyMap_continuationHom_apply_apply hM σ]
  have hle := ν'.map_actionHomologyFiltration_le hM (actP := actQ) (actQ := actP) (δ := -δ)
    (fun y x hyx ↦ hν' y x (by linarith)) n a
  rw [← sub_eq_add_neg] at hle
  exact hle ⟨_, hσ, rfl⟩

end ContinuationCocycle

/-! ### Morphisms of the coefficients -/

namespace TwistingCocycle

variable {N : Type uM} [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N]
  [SMulCommClass R Aᵐᵒᵖ N] {𝒩 : ℤ → Submodule R N} [DirectSum.Decomposition 𝒩]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece 𝒩] {dN : N →ₗ[R] N}
  (hN : IsDGRightModule h 𝒩 dN) (m : TwistingCocycle 𝒜 d P ind) (f : DGRightModuleHom hM hN)
  (act : P → ℝ)

/-- **A morphism of the coefficients preserves the action filtration**: the morphism of twisted
complexes induced by a morphism of DG right modules, which acts on the coefficient of every
generator, carries the classes of level `a` to classes of level `a`. -/
theorem map_actionHomologyFiltration_twistedCochainComplexMap_le (n : ℤ) (a : ℝ) :
    (m.actionHomologyFiltration hM act n a).map
        (HomologicalComplex.homologyMap (m.twistedCochainComplexMap hM hN f) n).hom ≤
      m.actionHomologyFiltration hN act n a := by
  rw [actionHomologyFiltration_def, actionHomologyFiltration_def]
  refine HomologicalComplex.map_moduleCatHomologyImage_le _ ?_
  rintro _ ⟨g, hg, rfl⟩
  rw [SetLike.mem_coe, mem_actionFiltration_generatorSubmodule_iff] at hg
  refine mem_actionFiltration_generatorSubmodule_iff.2 fun y hy ↦ ?_
  rw [twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply, Function.comp_apply, hg y hy,
    map_zero]

/-- A morphism of the coefficients does not raise spectral invariants. -/
theorem spectralInvariant_homologyMap_twistedCochainComplexMap_le {n : ℤ}
    (σ : (m.twistedCochainComplex dM hM).homology n) :
    spectralInvariant (m.actionHomologyFiltration hN act n)
        (HomologicalComplex.homologyMap (m.twistedCochainComplexMap hM hN f) n σ) ≤
      spectralInvariant (m.actionHomologyFiltration hM act n) σ :=
  spectralInvariant_le_of_imp fun a hσ ↦
    m.map_actionHomologyFiltration_twistedCochainComplexMap_le hM hN f act n a ⟨σ, hσ, rfl⟩

variable {f act}

/-- **A quasi-isomorphism of the coefficients identifies the action filtrations.** If the twisted
differential does not raise the action, the isomorphism on homology induced by a quasi-isomorphism
of DG right modules carries the classes of level `a` onto the classes of level `a`. -/
theorem map_actionHomologyFiltration_twistedCochainComplexMap_eq (hf : f.IsQuasiIso)
    (hm : ∀ x y, act x < act y → m.m x y = 0) (n : ℤ) (a : ℝ) :
    (m.actionHomologyFiltration hM act n a).map
        (HomologicalComplex.homologyMap (m.twistedCochainComplexMap hM hN f) n).hom =
      m.actionHomologyFiltration hN act n a := by
  classical
  rw [actionHomologyFiltration_eq_range_homologyMap hm,
    actionHomologyFiltration_eq_range_homologyMap hm]
  -- The quasi-isomorphism restricts to one between the sublevel complexes.
  have hq := (m.restrict {x | act x < a} (m.mul_eq_zero_of_forall_eq_zero
    (m.m_eq_zero_of_mem_setOf_lt hm))).quasiIso_twistedCochainComplexMap hM hN hf
  have hsurj := (ModuleCat.epi_iff_surjective (HomologicalComplex.homologyMap
    ((m.restrict {x | act x < a} (m.mul_eq_zero_of_forall_eq_zero
      (m.m_eq_zero_of_mem_setOf_lt hm))).twistedCochainComplexMap hM hN f) n)).1 inferInstance
  -- The inclusions of the sublevel complexes are natural in the coefficients.
  have hsq := congrArg ModuleCat.Hom.hom <| congrArg (HomologicalComplex.homologyMap · n) <|
    ContinuationCocycle.continuationHom_twistedCochainComplexMap hM hN
      (ContinuationCocycle.ofRestrict m h.map_one_eq_zero {x | act x < a}
        (m.m_eq_zero_of_mem_setOf_lt hm)) f
  simp only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp] at hsq
  exact LinearMap.map_range_eq_range_of_comp_eq _ hsurj hsq.symm

/-- **Spectral invariants depend on the coefficients only up to quasi-isomorphism.** If the twisted
differential does not raise the action, the isomorphism on homology induced by a quasi-isomorphism
of DG right modules preserves spectral invariants. -/
theorem spectralInvariant_homologyMap_twistedCochainComplexMap_eq (hf : f.IsQuasiIso)
    (hm : ∀ x y, act x < act y → m.m x y = 0) {n : ℤ}
    (σ : (m.twistedCochainComplex dM hM).homology n) :
    spectralInvariant (m.actionHomologyFiltration hN act n)
        (HomologicalComplex.homologyMap (m.twistedCochainComplexMap hM hN f) n σ) =
      spectralInvariant (m.actionHomologyFiltration hM act n) σ := by
  have := m.quasiIso_twistedCochainComplexMap hM hN hf
  rw [← spectralInvariant_map_linearEquiv
    (asIso (HomologicalComplex.homologyMap (m.twistedCochainComplexMap hM hN f) n)).toLinearEquiv]
  simp only [Iso.toLinearMap_toLinearEquiv, Iso.toLinearEquiv_apply, asIso_hom,
    m.map_actionHomologyFiltration_twistedCochainComplexMap_eq hM hN hf hm]

end TwistingCocycle

/-! ### Bijections of the generators that shift the action -/

namespace TwistingCocycle

variable [DecidableEq P] [DecidableEq Q] {mP : TwistingCocycle 𝒜 d P ind}
  {mQ : TwistingCocycle 𝒜 d Q indQ} {actP : P → ℝ} {actQ : Q → ℝ} {δ : ℝ}

/-- **A bijection of the generators that shifts the action shifts the action filtration.** If
`e : P ≃ Q` preserves the grading and the entries of the twisting cocycles, and lowers the action of
every generator by `δ`, the isomorphism of twisted complexes of `e` carries the classes of level `a`
of the action filtration of the homology onto the classes of level `a - δ`. -/
theorem map_actionHomologyFiltration_twistedCochainComplexIsoOfEquiv (e : P ≃ Q)
    (hind : ∀ x, indQ (e x) = ind x) (hm : ∀ x y, mQ.m (e x) (e y) = mP.m x y)
    (hδ : ∀ x, actQ (e x) = actP x - δ) (n : ℤ) (a : ℝ) :
    (mP.actionHomologyFiltration hM actP n a).map (HomologicalComplex.homologyMap
        (twistedCochainComplexIsoOfEquiv e hind hm hM).hom n).hom =
      mQ.actionHomologyFiltration hM actQ n (a - δ) := by
  -- The isomorphism is the continuation map of `e`, which lowers the action by `δ`, with inverse
  -- the continuation map of `e.symm`, which raises it by `δ`.
  rw [twistedCochainComplexIsoOfEquiv_hom, sub_eq_add_neg]
  refine ContinuationCocycle.map_actionHomologyFiltration_eq_of_homotopy_refl hM
    (.ofEq (ContinuationCocycle.ofEquiv_symm_comp_ofEquiv e hind hm
      (fun y ↦ by rw [← hind, e.apply_symm_apply])
      (fun x y ↦ by rw [← hm, e.apply_symm_apply, e.apply_symm_apply])).symm) (fun x y hxy ↦ ?_)
    (fun y x hyx ↦ ?_) n a
  · rw [ContinuationCocycle.ofEquiv_ν, ite_eq_right_iff]
    rintro rfl
    exact (by linarith [hδ x] : False).elim
  · rw [ContinuationCocycle.ofEquiv_ν, ite_eq_right_iff]
    rintro rfl
    have hy := hδ (e.symm y)
    rw [e.apply_symm_apply] at hy
    exact (by linarith : False).elim

/-- **A bijection of the generators that shifts the action shifts spectral invariants.** If
`e : P ≃ Q` preserves the grading and the entries of the twisting cocycles, and lowers the action of
every generator by `δ`, the isomorphism of twisted complexes of `e` lowers every spectral invariant
by `δ`. -/
theorem spectralInvariant_homologyMap_twistedCochainComplexIsoOfEquiv (e : P ≃ Q)
    (hind : ∀ x, indQ (e x) = ind x) (hm : ∀ x y, mQ.m (e x) (e y) = mP.m x y)
    (hδ : ∀ x, actQ (e x) = actP x - δ) {n : ℤ}
    (σ : (mP.twistedCochainComplex dM hM).homology n) :
    spectralInvariant (mQ.actionHomologyFiltration hM actQ n) (HomologicalComplex.homologyMap
        (twistedCochainComplexIsoOfEquiv e hind hm hM).hom n σ) =
      spectralInvariant (mP.actionHomologyFiltration hM actP n) σ - δ := by
  rw [← spectralInvariant_comp_add_right, ← spectralInvariant_map_linearEquiv
    (HomologicalComplex.homologyMapIso (twistedCochainComplexIsoOfEquiv e hind hm hM)
      n).toLinearEquiv]
  simp only [Iso.toLinearMap_toLinearEquiv, Iso.toLinearEquiv_apply,
    HomologicalComplex.homologyMapIso_hom,
    map_actionHomologyFiltration_twistedCochainComplexIsoOfEquiv hM e hind hm hδ,
    add_sub_cancel_right]

end TwistingCocycle

end TauCeti
