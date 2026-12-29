/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Cohomology.Continuous.Basic
public import TauCeti.Algebra.Lie.Current.ResidueCocycle
public import TauCeti.Algebra.Lie.Current.Topology
public import TauCeti.Algebra.Lie.Loop.Cocycle
public import Mathlib.Topology.LocallyConstant.Basic
-- Non-public: used only inside proofs.
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.RingTheory.LaurentSeries.CoefficientDuality
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Continuous cochains on formal currents

For formal currents `R⸨X⸩ ⊗[R] L` with their order topology, the continuity conditions of
`TauCeti.LieModule.Cohomology` take the concrete form of the joint-continuity criterion: writing
`a_N` for the currents of order at least `N`, a one-cochain is continuous when it vanishes on some
`a_N`, and an alternating two-cochain `c` is continuous when each `c u` vanishes on some `a_N` and
`c` vanishes on `a_N × a_N` for a single `N`. Since the bracket of currents is continuous,
coboundaries of continuous one-cochains with trivial coefficients are continuous two-cocycles.

The residue cocycle `(f ⊗ x, g ⊗ y) ↦ Res(f dg) Φ(x, y)` of an invariant symmetric form `Φ` is
continuous: every current pairs to zero with all currents of sufficiently high order, and the
pairing vanishes on the positive currents `a_0`. Its class in continuous second cohomology is
therefore defined, and it is nonzero as soon as `Φ` is nonzero; over a domain it has no torsion.
Indeed no multiple `t • c_Φ` with `t ≠ 0` is a coboundary of any one-cochain, continuous
or not: a coboundary with trivial coefficients takes equal values on `(X⁻¹ ⊗ x, X ⊗ y)` and
`(1 ⊗ x, 1 ⊗ y)`, whose brackets agree, while `t • c_Φ` takes `t Φ(x, y)` and `0` there.

Conversely, when `L` is finite-dimensional with nondegenerate Killing form over a field of
characteristic zero, for instance a semisimple Lie algebra, every continuous 2-cocycle `c` is
`c_Ψ + d₁₂ f` for an invariant symmetric form `Ψ` and a continuous one-cochain `f`. On polynomial
currents, the classification of `TauCeti.Algebra.Lie.Loop.Cocycle` writes `c` as `c_Ψ + d₁₂ g` for
some one-cochain `g`. Joint continuity makes `c` vanish on pairs of currents of order at least some
`N₀ ≥ 1`; since `L` is perfect, every mode `x_n` with `n ≥ 2 N₀` is a sum of brackets
`⁅y_{N₀}, z_{n - N₀}⁆`, so `g` vanishes on these modes. Composing `g` with truncation at `2 N₀`
therefore gives a continuous one-cochain `f` on formal currents extending `g`, and the continuous
cochains `c` and `c_Ψ + d₁₂ f` agree on the dense polynomial currents, hence everywhere. Density
alone would not suffice: it is the vanishing of `g` on high modes that makes `g` extend
continuously. When `Ψ` spans the invariant forms, every continuous 2-cocycle is thus
`t • c_Ψ + d₁₂ f`; for a simple Lie algebra over an algebraically closed field of characteristic
zero, the continuous second cohomology of its formal loop algebra is one-dimensional, spanned by
the residue class of the Killing form.

When `Ψ` is nonzero and spans the invariant forms, the classification extends to an arbitrary
vector space `Z` of coefficients with trivial action, of any dimension: `z ↦ [c_Ψ ⊗ z]`, the class
of `(f ⊗ x, g ⊗ y) ↦ Res(f dg) Ψ(x, y) • z`, is a linear equivalence from `Z` onto the continuous
second cohomology with coefficients in `Z`. Injectivity holds for torsion-free `Z` over a domain,
since a coboundary takes equal values on `(x_{-1}, y_1)` and `(x_0, y_0)`, while `c_Ψ ⊗ z` takes
`Ψ(x, y) • z` and `0` there. For surjectivity, each functional `φ` turns a continuous
cocycle `c` into a scalar one, which is `t_φ • c_Ψ` up to a coboundary. The scalars `t_φ` are the
values `φ z` at a single vector `z`, read off from the values of `c` at `(x_{-1}, y_1)` and
`(x_0, y_0)`. Since formal currents are perfect, the difference
`c - c_Ψ ⊗ z` is then the coboundary of a one-cochain with values in `Z`, which vanishes on the
currents of order at least `2 N` when `c` vanishes on pairs of currents of order at least `N`. No
finite-dimensionality of `Z` is needed, as no basis of `Z` is used.

## Main results

* `TauCeti.CurrentAlgebra.mem_continuousTwoCochain_iff_orderSubmodule`: the joint-continuity
  criterion for two-cochains on formal currents.
* `TauCeti.CurrentAlgebra.d₁₂_mem_continuousTwoCocycle_of_isTrivial`: coboundaries of continuous
  one-cochains with trivial coefficients are continuous two-cocycles.
* `TauCeti.CurrentAlgebra.continuous_residuePairing`: the residue pairing is jointly continuous.
* `TauCeti.CurrentAlgebra.twoCochainOfBilinear_mem_continuousTwoCocycle`: the residue cocycle is
  continuous.
* `TauCeti.CurrentAlgebra.isLocallyConstant_residueProductPairing`,
  `TauCeti.CurrentAlgebra.isLocallyConstant_residueProductPairing_left`: the residue product pairing
  is locally constant in each variable.
* `TauCeti.CurrentAlgebra.isLocallyConstant_coeff_baseChange_rTensor`: so is the residue of the
  pairing with a fixed current over an extension of the coefficient ring.
* `TauCeti.CurrentAlgebra.residueClass`: its class in continuous second cohomology.
* `TauCeti.CurrentAlgebra.residueClass_add`, `TauCeti.CurrentAlgebra.residueClass_smul`: the
  residue class is linear in the form.
* `TauCeti.CurrentAlgebra.smul_residueClass_eq_zero_iff`: a multiple of the residue class of a
  nonzero form over a domain vanishes only when the scalar does.
* `TauCeti.CurrentAlgebra.residueClass_inj`: distinct invariant symmetric forms have distinct
  residue classes over every commutative ring.
* `TauCeti.CurrentAlgebra.exists_eq_twoCochainOfBilinear_add_d₁₂`: every continuous 2-cocycle is
  the residue cocycle of an invariant symmetric form plus a continuous coboundary.
* `TauCeti.CurrentAlgebra.exists_eq_smul_twoCochainOfBilinear_add_d₁₂`: when `Ψ` spans the
  invariant forms, every continuous 2-cocycle is a multiple of the residue cocycle of `Ψ` plus a
  continuous coboundary.
* `TauCeti.CurrentAlgebra.residueClassMap`: the residue class `z ↦ [c_Φ ⊗ z]` with coefficients
  in a module `Z` with trivial action.
* `TauCeti.CurrentAlgebra.residueClassMap_injective`: it is injective for a nonzero form over a
  domain and torsion-free `Z`.
* `TauCeti.CurrentAlgebra.exists_eq_twoCochainOfBilinearSMulRight_add_d₁₂`: for a form `Ψ`
  spanning the invariant forms, every continuous 2-cocycle with values in a vector space `Z` is a
  residue cocycle `c_Ψ ⊗ z` plus a continuous coboundary.
* `TauCeti.CurrentAlgebra.residueClassEquiv`: for a nonzero form `Ψ` spanning the invariant forms,
  the linear equivalence `z ↦ [c_Ψ ⊗ z]` from any vector space `Z` onto continuous second
  cohomology with coefficients in `Z`.
* `TauCeti.CurrentAlgebra.finrank_continuousSecondCohomology_eq_one`: for a simple Lie algebra
  over an algebraically closed field of characteristic zero, continuous second cohomology of
  formal currents is one-dimensional.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §1.3, for the continuous cohomology of
  the formal loop algebra and its residue class. Frenkel's cocycle (1.3-3) for an invariant form
  `κ` is the residue cocycle of `-κ` here.
-/

public section

noncomputable section

open Filter Topology
open scoped TensorProduct LaurentSeries

namespace TauCeti.CurrentAlgebra

open _root_.LieModule.Cohomology TauCeti.LieModule.Cohomology

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

/-- The residue product pairing `Res(f g dt) Φ(x, y)` with a fixed current is locally constant: it
vanishes on the currents of high order. -/
theorem isLocallyConstant_residueProductPairing (R V : Type*) [CommRing R] [AddCommGroup V]
    [Module R V] (Φ : LinearMap.BilinForm R V) (u : currentAlgebra R V) :
    IsLocallyConstant (residueProductPairing R V Φ u) := by
  obtain ⟨M, hM⟩ := exists_mem_orderSubmodule R V u
  refine (residueProductPairing R V Φ u).toAddMonoidHom.isLocallyConstant_of_isOpen_ker <|
    (AddMonoidHom.isOpen_ker_iff_eventually_eq_zero _).2 ?_
  filter_upwards [orderSubmodule_mem_nhds_zero R V (-M)] with w hw
  exact residueProductPairing_eq_zero_of_mem_orderSubmodule R V Φ hM hw (by omega)

/-- The residue product pairing `Res(f g dt) Φ(x, y)` is locally constant in its first variable: it
vanishes on the currents of high order. -/
theorem isLocallyConstant_residueProductPairing_left (R V : Type*) [CommRing R] [AddCommGroup V]
    [Module R V] (Φ : LinearMap.BilinForm R V) (v : currentAlgebra R V) :
    IsLocallyConstant fun u ↦ residueProductPairing R V Φ u v := by
  obtain ⟨M, hM⟩ := exists_mem_orderSubmodule R V v
  refine ((residueProductPairing R V Φ).flip v).toAddMonoidHom.isLocallyConstant_of_isOpen_ker <|
    (AddMonoidHom.isOpen_ker_iff_eventually_eq_zero _).2 ?_
  filter_upwards [orderSubmodule_mem_nhds_zero R V (-M)] with u hu
  exact residueProductPairing_eq_zero_of_mem_orderSubmodule R V Φ hu hM (by omega)

/-- The residue `Res Φ(A, u) dt` of the pairing with a fixed current `A ∈ S((t)) ⊗[R] V` over a
commutative `R`-algebra `S` is a locally constant function of the current `u` over `R`. -/
theorem isLocallyConstant_coeff_baseChange_rTensor {R S V : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup V] [Module R V] (Φ : LinearMap.BilinForm R V) (A : S⸨X⸩ ⊗[R] V) :
    IsLocallyConstant fun u : currentAlgebra R V ↦ (LinearMap.BilinForm.baseChange S⸨X⸩ Φ A
      ((HahnSeries.mapAlgHom (Algebra.ofId R S)).toLinearMap.rTensor V u)).coeff (-1) := by
  induction A using TensorProduct.inductionOn with
  | add A B hA hB => simpa [Pi.add_def] using hA.add hB
  | tmul f x =>
    obtain ⟨M, hM⟩ : ∃ M : ℤ, (M : WithTop ℤ) ≤ f.orderTop := by
      rcases eq_or_ne f 0 with rfl | hf
      · exact ⟨0, by simp⟩
      · exact ⟨f.order, (HahnSeries.order_eq_orderTop_of_ne_zero hf).le⟩
    let F : currentAlgebra R V →ₗ[R] S := HahnSeries.coeff.linearMap (-1) ∘ₗ
      (LinearMap.BilinForm.baseChange S⸨X⸩ Φ (f ⊗ₜ x)).restrictScalars R ∘ₗ
        (HahnSeries.mapAlgHom (Algebra.ofId R S)).toLinearMap.rTensor V
    refine F.toAddMonoidHom.isLocallyConstant_of_isOpen_ker <|
      (AddMonoidHom.isOpen_ker_iff_eventually_eq_zero _).2 ?_
    filter_upwards [orderSubmodule_mem_nhds_zero R V (-M)] with u hu
    rw [SetLike.mem_coe, orderSubmodule_def] at hu
    refine LinearMap.mem_ker.1 (Submodule.span_le.2 ?_ hu : u ∈ LinearMap.ker F)
    rintro _ ⟨g, y, hg, rfl⟩
    have h := TauCeti.LaurentSeries.residueForm_eq_zero_of_mem_lattice
      (TauCeti.LaurentSeries.mem_lattice_iff_le_orderTop.2 hM)
      (TauCeti.LaurentSeries.mem_lattice_iff_le_orderTop.2
        (hg.trans (HahnSeries.orderTop_le_orderTop_mapRingHom g (algebraMap R S))))
      (add_neg_cancel M).ge
    rw [TauCeti.LaurentSeries.residueForm_apply] at h
    simp [F, HahnSeries.mapAlgHom_ofId_apply, h]

/-- The residue pairing of formal currents is jointly continuous, for any topology on the
coefficient ring. -/
theorem continuous_residuePairing (R V : Type*) [CommRing R] [tR : TopologicalSpace R]
    [AddCommGroup V] [Module R V] (Φ : LinearMap.BilinForm R V) :
    Continuous fun p : currentAlgebra R V × currentAlgebra R V ↦ residuePairing R V Φ p.1 p.2 := by
  -- The pairing is continuous into the discrete topology, hence into any topology.
  refine continuous_le_rng (bot_le : ⊥ ≤ tR) ?_
  clear tR
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have : ContinuousAdd R := ⟨continuous_of_discreteTopology⟩
  have h0 := hasBasis_nhds_zero R V
  let B : currentAlgebra R V →+ currentAlgebra R V →+ R :=
    AddMonoidHom.mk' (fun u ↦ (residuePairing R V Φ u).toAddMonoidHom) fun _ _ ↦ by ext; simp
  refine continuous_of_continuousAt_zero₂ B ?_ (fun u ↦ ?_) (fun v ↦ ?_)
  · rw [ContinuousAt, nhds_prod_eq, map_zero, nhds_discrete R, tendsto_pure,
      h0.prod_self.eventually_iff]
    exact ⟨0, trivial, fun p hp ↦
      residuePairing_eq_zero_of_mem_orderSubmodule_zero R V Φ hp.1 hp.2⟩
  · obtain ⟨N, hN⟩ := exists_orderSubmodule_le_ker_residuePairing R V Φ u
    rw [ContinuousAt, map_zero, nhds_discrete R, tendsto_pure, h0.eventually_iff]
    exact ⟨N, trivial, fun v hv ↦ LinearMap.mem_ker.1 (hN hv)⟩
  · obtain ⟨M, hM⟩ := exists_mem_orderSubmodule R V v
    rw [ContinuousAt, map_zero, zero_apply, nhds_discrete R, tendsto_pure, h0.eventually_iff]
    exact ⟨1 - M, trivial, fun u hu ↦
      residuePairing_eq_zero_of_mem_orderSubmodule R V Φ hu hM (by omega)⟩

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]

/-- A one-cochain on formal currents is continuous exactly when it vanishes on all currents of
some order `N`. -/
theorem mem_continuousOneCochain_iff_orderSubmodule {f : oneCochain R (currentAlgebra R L) M} :
    f ∈ continuousOneCochain R (currentAlgebra R L) M ↔
      ∃ N : ℤ, ∀ u ∈ orderSubmodule R L N, f u = 0 := by
  simp [mem_continuousOneCochain_iff,
    (hasBasis_nhds_zero R L).eventually_iff]

/-- **The joint-continuity criterion on formal currents.** An alternating two-cochain `c` on
formal currents is continuous exactly when each partial map `c u` vanishes on the currents of some
order, and `c` vanishes on all pairs of currents of order at least a single `N`. -/
theorem mem_continuousTwoCochain_iff_orderSubmodule {c : twoCochain R (currentAlgebra R L) M} :
    c ∈ continuousTwoCochain R (currentAlgebra R L) M ↔
      (∀ u, ∃ N : ℤ, ∀ v ∈ orderSubmodule R L N, c u v = 0) ∧
        ∃ N : ℤ, ∀ u ∈ orderSubmodule R L N, ∀ v ∈ orderSubmodule R L N, c u v = 0 := by
  simp [mem_continuousTwoCochain_iff_of_hasBasis (hasBasis_nhds_zero R L)]

/-- Coboundaries of continuous one-cochains on formal currents with trivial coefficients are
continuous two-cocycles. -/
theorem d₁₂_mem_continuousTwoCocycle_of_isTrivial [LieRingModule (currentAlgebra R L) M]
    [LieModule R (currentAlgebra R L) M] [LieModule.IsTrivial (currentAlgebra R L) M]
    {f : oneCochain R (currentAlgebra R L) M}
    (hf : f ∈ continuousOneCochain R (currentAlgebra R L) M) :
    d₁₂ R (currentAlgebra R L) M f ∈ continuousTwoCocycle R (currentAlgebra R L) M :=
  d₁₂_mem_continuousTwoCocycle (continuous_lie R L)
    (fun m ↦ Eventually.of_forall fun u ↦ trivial_lie_zero _ M u m) hf

variable (R L)

/-- The residue 2-cochain of a symmetric form is continuous. -/
theorem twoCochainOfBilinear_mem_continuousTwoCochain (Φ : LinearMap.BilinForm R L)
    (hΦ : Φ.IsSymm) :
    twoCochainOfBilinear R L Φ hΦ ∈
      continuousTwoCochain R (currentAlgebra R L) (TrivialLieModule R (currentAlgebra R L) R) := by
  refine mem_continuousTwoCochain_iff_orderSubmodule.mpr ⟨fun u ↦ ?_, ⟨0, fun u hu v hv ↦ ?_⟩⟩
  · obtain ⟨N, hN⟩ := exists_orderSubmodule_le_ker_residuePairing R L Φ u
    exact ⟨N, fun v hv ↦ by simp [LinearMap.mem_ker.mp (hN hv)]⟩
  · simp [residuePairing_eq_zero_of_mem_orderSubmodule_zero R L Φ hu hv]

/-- The residue 2-cocycle of an invariant symmetric form is a continuous 2-cocycle. -/
theorem twoCochainOfBilinear_mem_continuousTwoCocycle (Φ : LinearMap.BilinForm R L)
    (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) :
    twoCochainOfBilinear R L Φ hΦs ∈
      continuousTwoCocycle R (currentAlgebra R L) (TrivialLieModule R (currentAlgebra R L) R) :=
  mem_continuousTwoCocycle_iff.mpr ⟨twoCochainOfBilinear_mem_continuousTwoCochain R L Φ hΦs,
    twoCocycleOfBilinear_coe R L Φ hΦ hΦs ▸ (twoCocycleOfBilinear R L Φ hΦ hΦs).property⟩

/-- The residue class of an invariant symmetric form `Φ`: the class of the residue cocycle
`(f ⊗ x, g ⊗ y) ↦ Res(f dg) Φ(x, y)` in the continuous second cohomology of formal currents with
trivial coefficients. -/
def residueClass (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) :
    continuousSecondCohomology R (currentAlgebra R L) (TrivialLieModule R (currentAlgebra R L) R) :=
  continuousSecondCohomologyMk R (currentAlgebra R L) (TrivialLieModule R (currentAlgebra R L) R)
    ⟨twoCochainOfBilinear R L Φ hΦs, twoCochainOfBilinear_mem_continuousTwoCocycle R L Φ hΦ hΦs⟩

variable {R L}

/-- The residue class is represented by the residue cocycle. -/
theorem residueClass_eq_mk (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L)
    (hΦs : Φ.IsSymm) :
    residueClass R L Φ hΦ hΦs =
      continuousSecondCohomologyMk R (currentAlgebra R L)
        (TrivialLieModule R (currentAlgebra R L) R) ⟨twoCochainOfBilinear R L Φ hΦs,
        twoCochainOfBilinear_mem_continuousTwoCocycle R L Φ hΦ hΦs⟩ :=
  (rfl)

/-- The residue class is additive in the form. -/
@[simp]
theorem residueClass_add {Φ Ψ : LinearMap.BilinForm R L} (hΦ : Φ.lieInvariant L)
    (hΦs : Φ.IsSymm) (hΨ : Ψ.lieInvariant L) (hΨs : Ψ.IsSymm) (hΦΨ : (Φ + Ψ).lieInvariant L)
    (hΦΨs : (Φ + Ψ).IsSymm) :
    residueClass R L (Φ + Ψ) hΦΨ hΦΨs =
      residueClass R L Φ hΦ hΦs + residueClass R L Ψ hΨ hΨs := by
  simp only [residueClass_eq_mk, ← map_add]
  congr 1
  refine Subtype.ext <| Subtype.ext <| LinearMap.ext₂ fun u v ↦ ?_
  simp

/-- Rescaling the form rescales its residue class. -/
@[simp]
theorem residueClass_smul (r : R) {Φ : LinearMap.BilinForm R L} (hΦ : Φ.lieInvariant L)
    (hΦs : Φ.IsSymm) (hrΦ : (r • Φ).lieInvariant L) (hrΦs : (r • Φ).IsSymm) :
    residueClass R L (r • Φ) hrΦ hrΦs = r • residueClass R L Φ hΦ hΦs := by
  simp only [residueClass_eq_mk, ← map_smul]
  congr 1
  refine Subtype.ext ?_
  simpa using twoCochainOfBilinear_smul R L r Φ hΦs hrΦs

/-- The residue class of the zero form is zero. -/
@[simp]
theorem residueClass_zero (h0 : (0 : LinearMap.BilinForm R L).lieInvariant L)
    (h0s : (0 : LinearMap.BilinForm R L).IsSymm) : residueClass R L 0 h0 h0s = 0 := by
  simpa using residueClass_smul (0 : R) h0 h0s (by simpa using h0) (by simp)

/-- **A continuous class determines its form.** Over every commutative ring, two invariant
symmetric forms have the same residue class exactly when they are equal. -/
@[simp]
theorem residueClass_inj {Φ Ψ : LinearMap.BilinForm R L}
    (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (hΨ : Ψ.lieInvariant L) (hΨs : Ψ.IsSymm) :
    residueClass R L Φ hΦ hΦs = residueClass R L Ψ hΨ hΨs ↔ Φ = Ψ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  rw [residueClass_eq_mk, residueClass_eq_mk, continuousSecondCohomologyMk_eq_iff] at h
  obtain ⟨f, -, hf⟩ := h
  set eC := TrivialLieModule.equiv R (currentAlgebra R L) R
  have hval (u v : currentAlgebra R L) :
      -eC (f ⁅u, v⁆) = residuePairing R L Φ u v - residuePairing R L Ψ u v := by
    simpa [d₁₂_apply_apply_ofTrivial, eC, trivial_lie_zero] using congrArg (fun c ↦ eC (c u v)) hf
  -- The coboundary is the residue cocycle of `Φ - Ψ`, with coefficient `1`.
  refine sub_eq_zero.mp (LinearMap.ext₂ fun x y ↦ ?_)
  have := smul_eq_zero_of_neg_apply_lie_eq (Φ - Ψ) (fun u ↦ eC (f u)) 1 (fun u v ↦ by
    have h : residuePairing R L Φ u v =
        residuePairing R L (Φ - Ψ) u v + residuePairing R L Ψ u v := by
      conv_lhs => rw [← sub_add_cancel Φ Ψ, residuePairing_add]
      rfl
    rw [hval, smul_eq_mul, mul_one, h]
    ring) x y
  simpa using this

/-- **A residue class vanishes exactly when its form does.** Over every commutative ring. -/
@[simp]
theorem residueClass_eq_zero_iff {Φ : LinearMap.BilinForm R L}
    (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) :
    residueClass R L Φ hΦ hΦs = 0 ↔ Φ = 0 := by
  have h0i : (0 : LinearMap.BilinForm R L).lieInvariant L := fun x y z ↦ by simp
  have h0s : (0 : LinearMap.BilinForm R L).IsSymm := ⟨fun _ _ ↦ by simp⟩
  rw [← residueClass_zero h0i h0s, residueClass_inj]

/-- The residue class of a nonzero invariant symmetric form is nonzero over every commutative
ring. -/
theorem residueClass_ne_zero {Φ : LinearMap.BilinForm R L}
    (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (hΦ0 : Φ ≠ 0) :
    residueClass R L Φ hΦ hΦs ≠ 0 :=
  fun h ↦ hΦ0 ((residueClass_eq_zero_iff hΦ hΦs).mp h)

/-- A multiple `t • [c_Φ]` of a residue class vanishes exactly when `t • Φ` does, over every
commutative ring. -/
theorem smul_residueClass_eq_zero_iff_smul_eq_zero {Φ : LinearMap.BilinForm R L}
    (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (t : R) :
    t • residueClass R L Φ hΦ hΦs = 0 ↔ t • Φ = 0 := by
  have hti : (t • Φ).lieInvariant L := fun x y z ↦ by simp [hΦ x y z]
  have hts : (t • Φ).IsSymm := ⟨fun x y ↦ by simp [hΦs.eq x y]⟩
  rw [← residueClass_smul t hΦ hΦs hti hts, residueClass_eq_zero_iff]

/-- **The residue class of a nonzero form is torsion-free.** Over a domain, a multiple
`t • [c_Φ]` of the residue class of a nonzero invariant symmetric form vanishes in continuous
second cohomology only for `t = 0`. -/
theorem smul_residueClass_eq_zero_iff [IsDomain R] {Φ : LinearMap.BilinForm R L}
    (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (hΦ0 : Φ ≠ 0) (t : R) :
    t • residueClass R L Φ hΦ hΦs = 0 ↔ t = 0 := by
  rw [smul_residueClass_eq_zero_iff_smul_eq_zero, smul_eq_zero_iff_left hΦ0]

section Coefficients

variable {Z : Type*} [AddCommGroup Z] [Module R Z]

variable (R L) in
/-- The residue cochain with coefficients in a module `Z` with trivial action, of an invariant
symmetric form `Φ`, is a continuous 2-cocycle. Invariance of `Φ` is what makes the residue
cochain a cocycle. -/
theorem twoCochainOfBilinearSMulRight_mem_continuousTwoCocycle (Φ : LinearMap.BilinForm R L)
    (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (z : Z) :
    twoCochainOfBilinearSMulRight R L Φ hΦs z ∈
      continuousTwoCocycle R (currentAlgebra R L) (TrivialLieModule R (currentAlgebra R L) Z) := by
  -- Push the scalar residue cocycle forward along `t ↦ t • z`.
  have h := twoCochainMap_id_mem_continuousTwoCocycle
    ((TrivialLieModule.equiv R (currentAlgebra R L) Z).symm.toLinearMap ∘ₗ
      LinearMap.toSpanSingleton R Z z ∘ₗ
      (TrivialLieModule.equiv R (currentAlgebra R L) R).toLinearMap)
    (twoCochainOfBilinear_mem_continuousTwoCocycle R L Φ hΦ hΦs)
  rwa [← twoCochainOfBilinearSMulRight_one, twoCochainMap_twoCochainOfBilinearSMulRight,
    LinearMap.toSpanSingleton_apply, one_smul] at h

variable (R L) in
/-- The residue class with coefficients in a module `Z` with trivial action: the linear map sending
`z : Z` to the class of the residue cocycle `(f ⊗ x, g ⊗ y) ↦ Res(f dg) Φ(x, y) • z` in the
continuous second cohomology of formal currents. For `Z = R` it sends `t` to `t • residueClass`.
-/
def residueClassMap (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) :
    Z →ₗ[R] continuousSecondCohomology R (currentAlgebra R L)
      (TrivialLieModule R (currentAlgebra R L) Z) :=
  continuousSecondCohomologyMk R (currentAlgebra R L) (TrivialLieModule R (currentAlgebra R L) Z) ∘ₗ
    (twoCochainOfBilinearSMulRight R L Φ hΦs).codRestrict _
    (twoCochainOfBilinearSMulRight_mem_continuousTwoCocycle R L Φ hΦ hΦs)

/-- The residue class with coefficients in `Z` is represented by the residue cocycle. -/
theorem residueClassMap_apply (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L)
    (hΦs : Φ.IsSymm) (z : Z) :
    residueClassMap R L Φ hΦ hΦs z =
      continuousSecondCohomologyMk R (currentAlgebra R L)
        (TrivialLieModule R (currentAlgebra R L) Z) ⟨twoCochainOfBilinearSMulRight R L Φ hΦs z,
        twoCochainOfBilinearSMulRight_mem_continuousTwoCocycle R L Φ hΦ hΦs z⟩ :=
  (rfl)

/-- For `Z = R`, the residue class with coefficient `t` is `t • residueClass`. -/
@[simp]
theorem residueClassMap_self (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L)
    (hΦs : Φ.IsSymm) (t : R) :
    residueClassMap R L Φ hΦ hΦs t = t • residueClass R L Φ hΦ hΦs := by
  conv_lhs => rw [← mul_one t, ← smul_eq_mul, map_smul]
  simp only [residueClassMap_apply, residueClass_eq_mk, twoCochainOfBilinearSMulRight_one]

/-- **Residue classes with coefficients detect their coefficient.** Over a domain, the residue
class of a nonzero invariant symmetric form with coefficients in a torsion-free module `Z`, for
instance any vector space, is injective in its coefficient. -/
theorem residueClassMap_injective [IsDomain R] [Module.IsTorsionFree R Z]
    {Φ : LinearMap.BilinForm R L} (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (hΦ0 : Φ ≠ 0) :
    Function.Injective (residueClassMap R L Φ hΦ hΦs (Z := Z)) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
  rw [residueClassMap_apply, continuousSecondCohomologyMk_eq_zero_iff] at hz
  obtain ⟨f, -, hdf⟩ := hz
  set eZ := TrivialLieModule.equiv R (currentAlgebra R L) Z
  have hval (u v : currentAlgebra R L) : -eZ (f ⁅u, v⁆) = residuePairing R L Φ u v • z := by
    simpa [d₁₂_apply_apply_ofTrivial, eZ, trivial_lie_zero] using
      congrArg (fun c ↦ eZ (c u v)) hdf
  obtain ⟨x, y, hxy⟩ : ∃ x y : L, Φ x y ≠ 0 := by
    by_contra! h'
    exact hΦ0 (LinearMap.ext₂ h')
  exact (smul_eq_zero.mp
    (smul_eq_zero_of_neg_apply_lie_eq Φ (fun u ↦ eZ (f u)) z hval x y)).resolve_left hxy

/-- A linear map on polynomial currents which vanishes on all modes `t^n ⊗ x` with `n ≥ N`
extends to a continuous one-cochain on formal currents with trivial coefficients, by truncating
below `N`. -/
theorem exists_mem_continuousOneCochain_apply_ofLoop_eq {N : ℤ}
    (g : LieAlgebra.loopAlgebra R ℤ L →ₗ[R] Z)
    (hg : ∀ n, N ≤ n → ∀ x, g (AddMonoidAlgebra.single n 1 ⊗ₜ x) = 0) :
    ∃ f ∈ continuousOneCochain R (currentAlgebra R L)
        (TrivialLieModule R (currentAlgebra R L) Z),
      ∀ p, TrivialLieModule.equiv R (currentAlgebra R L) Z (f (ofLoop R L p)) = g p := by
  set e := TrivialLieModule.equiv R (currentAlgebra R L) Z
  refine ⟨e.symm.toLinearMap ∘ₗ g ∘ₗ trunc R L N,
    mem_continuousOneCochain_iff_orderSubmodule.mpr ⟨N, fun u hu ↦ by
      simp [trunc_eq_zero_of_mem_orderSubmodule R L hu]⟩, fun p ↦ ?_⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    apply_trunc_ofLoop R L g hg]

end Coefficients

section Classification

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [_root_.LieAlgebra.IsKilling K L]

open _root_.LieAlgebra

/-- **Every continuous 2-cocycle on formal currents is a residue cocycle up to a continuous
coboundary.** Let `L` be a finite-dimensional Lie algebra with nondegenerate Killing form over a
field of characteristic zero, for instance a semisimple Lie algebra. Every continuous 2-cocycle
with trivial coefficients on formal currents is `c_Ψ + d₁₂ f` for an invariant symmetric form `Ψ`
on `L` and a continuous one-cochain `f`. -/
theorem exists_eq_twoCochainOfBilinear_add_d₁₂ {c : twoCochain K (currentAlgebra K L)
      (TrivialLieModule K (currentAlgebra K L) K)}
    (hc : c ∈ continuousTwoCocycle K (currentAlgebra K L)
      (TrivialLieModule K (currentAlgebra K L) K)) :
    ∃ (Ψ : LinearMap.BilinForm K L) (_ : Ψ.lieInvariant L) (hΨs : Ψ.IsSymm),
      ∃ f ∈ continuousOneCochain K (currentAlgebra K L)
        (TrivialLieModule K (currentAlgebra K L) K),
      c = twoCochainOfBilinear K L Ψ hΨs + d₁₂ K _ _ f := by
  set eC := TrivialLieModule.equiv K (currentAlgebra K L) K
  set eP := TrivialLieModule.equiv K (loopAlgebra K ℤ L) K
  obtain ⟨hcc, hcz⟩ := mem_continuousTwoCocycle_iff.mp hc
  -- On polynomial currents, `c` is `c_Ψ + d₁₂ g` for some, a priori discontinuous, `g`.
  obtain ⟨Ψ, hΨ, hΨs, g, hcP⟩ :=
    TauCeti.LieAlgebra.LoopAlgebra.exists_eq_twoCochainOfBilinear_add_d₁₂ ⟨_,
      twoCochainMap_mem_twoCocycle (eP.symm.toLinearMap ∘ₗ eC.toLinearMap) (ofLoop K L) hcz⟩
  have hcP_apply (u v : loopAlgebra K ℤ L) : eC (c (ofLoop K L u) (ofLoop K L v)) =
      eP (LoopAlgebra.twoCochainOfBilinear K ℤ L Ψ hΨs u v) - eP (g ⁅u, v⁆) := by
    have h := congrArg (fun c' ↦ eP (c' u v)) hcP
    simp only [twoCochainMap_apply_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, add_apply_apply, map_add, d₁₂_apply_apply_ofTrivial,
      map_neg] at h
    rw [h, sub_eq_add_neg]
  -- By joint continuity, `c` vanishes on pairs of currents of order at least `N₀ ≥ 1`.
  obtain ⟨N, hN⟩ := (mem_continuousTwoCochain_iff_orderSubmodule.mp hcc).2
  set N₀ := max N 1
  have hmode (a : ℤ) (x : L) (ha : N₀ ≤ a) :
      ofLoop K L (AddMonoidAlgebra.single a 1 ⊗ₜ x) ∈ orderSubmodule K L N :=
    orderSubmodule_antitone K L (le_trans (le_max_left N 1) ha)
      (ofLoop_single_tmul_mem_orderSubmodule K L a x)
  -- Hence `g` vanishes on the modes `x_n` with `n ≥ 2 N₀`: since `L` is perfect, `x_n` is a sum
  -- of brackets of modes of order at least `N₀`, on which both `c` and `c_Ψ` vanish.
  have hg_mode (n : ℤ) (hn : 2 * N₀ ≤ n) (x : L) : g (AddMonoidAlgebra.single n 1 ⊗ₜ x) = 0 := by
    have hx := TauCeti.LieAlgebra.LoopAlgebra.single_add_tmul_mem_span_lie
      (derivedSeries_one_eq_top_of_isKilling K L) N₀ (n - N₀) x
    rw [add_sub_cancel] at hx
    refine LinearMap.mem_ker.mp (Submodule.span_le.mpr ?_ hx)
    rintro _ ⟨y, z, rfl⟩
    have h := hcP_apply (AddMonoidAlgebra.single N₀ 1 ⊗ₜ y)
      (AddMonoidAlgebra.single (n - N₀) 1 ⊗ₜ z)
    rw [hN _ (hmode _ _ le_rfl) _ (hmode _ _ (by omega))] at h
    simp only [map_zero, LoopAlgebra.twoCochainOfBilinear_apply_apply,
      TauCeti.LieAlgebra.LoopAlgebra.residuePairing_single_tmul,
      show N₀ + (n - N₀) ≠ 0 by omega, ↓reduceIte, zero_sub, zero_eq_neg] at h
    exact eP.injective (by rw [h, map_zero])
  -- Truncating at `2 N₀` extends `g` to a continuous one-cochain `f` on formal currents.
  obtain ⟨f, hf, hf_ofLoop⟩ := exists_mem_continuousOneCochain_apply_ofLoop_eq (R := K) (L := L)
    (Z := K) (eP.toLinearMap ∘ₗ g) (N := 2 * N₀) fun n hn x ↦ by
      simp only [LinearMap.comp_apply, hg_mode n hn x, map_zero]
  replace hf_ofLoop (p : loopAlgebra K ℤ L) : eC (f (ofLoop K L p)) = eP (g p) := hf_ofLoop p
  -- Both sides are continuous and agree on the dense polynomial currents.
  refine ⟨Ψ, hΨ, hΨs, f, hf, continuousTwoCochain_ext_on hcc
    (add_mem (twoCochainOfBilinear_mem_continuousTwoCochain K L Ψ hΨs)
      (mem_continuousTwoCocycle_iff.mp (d₁₂_mem_continuousTwoCocycle_of_isTrivial hf)).1)
    (denseRange_ofLoop K L) ?_⟩
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  apply eC.injective
  simp only [hcP_apply, add_apply_apply, map_add, d₁₂_apply_apply_ofTrivial, map_neg,
    ← LieHom.map_lie, hf_ofLoop]
  rw [twoCochainOfBilinear_ofLoop]
  ring

/-- **Every continuous 2-cocycle on formal currents is a multiple of a spanning residue cocycle up
to a continuous coboundary.** Under the hypotheses of `exists_eq_twoCochainOfBilinear_add_d₁₂`,
let `Ψ` be a symmetric form on `L` spanning the invariant forms. Every continuous 2-cocycle with
trivial coefficients on formal currents is `t • c_Ψ + d₁₂ f` for a scalar `t` and a continuous
one-cochain `f`. -/
theorem exists_eq_smul_twoCochainOfBilinear_add_d₁₂ {Ψ : LinearMap.BilinForm K L}
    (hΨs : Ψ.IsSymm)
    (hspan : ∀ Φ : LinearMap.BilinForm K L, Φ.lieInvariant L → ∃ t : K, Φ = t • Ψ)
    {c : twoCochain K (currentAlgebra K L) (TrivialLieModule K (currentAlgebra K L) K)}
    (hc : c ∈ continuousTwoCocycle K (currentAlgebra K L)
      (TrivialLieModule K (currentAlgebra K L) K)) :
    ∃ t : K, ∃ f ∈ continuousOneCochain K (currentAlgebra K L)
        (TrivialLieModule K (currentAlgebra K L) K),
      c = t • twoCochainOfBilinear K L Ψ hΨs + d₁₂ K _ _ f := by
  obtain ⟨Φ, hΦ, hΦs, f, hf, rfl⟩ := exists_eq_twoCochainOfBilinear_add_d₁₂ hc
  obtain ⟨t, rfl⟩ := hspan Φ hΦ
  exact ⟨t, f, hf, by rw [twoCochainOfBilinear_smul K L t Ψ hΨs hΦs]⟩

variable {Z : Type*} [AddCommGroup Z] [Module K Z]

/-- **Every continuous 2-cocycle with discrete coefficients is a residue cocycle up to a continuous
coboundary.** Under the hypotheses of `exists_eq_smul_twoCochainOfBilinear_add_d₁₂`, let `Z` be
any vector space with trivial action, of arbitrary dimension. Every continuous 2-cocycle on formal
currents with values in `Z` is `c_Ψ ⊗ z + d₁₂ f` for a vector `z` and a continuous one-cochain
`f`. -/
theorem exists_eq_twoCochainOfBilinearSMulRight_add_d₁₂ {Ψ : LinearMap.BilinForm K L}
    (hΨs : Ψ.IsSymm)
    (hspan : ∀ Φ : LinearMap.BilinForm K L, Φ.lieInvariant L → ∃ t : K, Φ = t • Ψ)
    {c : twoCochain K (currentAlgebra K L)
      (TrivialLieModule K (currentAlgebra K L) Z)}
    (hc : c ∈ continuousTwoCocycle K (currentAlgebra K L)
      (TrivialLieModule K (currentAlgebra K L) Z)) :
    ∃ z : Z, ∃ f ∈ continuousOneCochain K (currentAlgebra K L)
        (TrivialLieModule K (currentAlgebra K L) Z),
      c = twoCochainOfBilinearSMulRight K L Ψ hΨs z + d₁₂ K _ _ f := by
  -- For trivial `L` every cochain vanishes; otherwise the Killing form is a nonzero invariant
  -- form, so `hspan` makes `Ψ` nonzero.
  rcases subsingleton_or_nontrivial L with hL | hL
  · have : Subsingleton (currentAlgebra K L) := inferInstance
    refine ⟨0, 0, zero_mem _, Subtype.ext (LinearMap.ext₂ fun a b ↦ ?_)⟩
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    simp
  have hΨ0 : Ψ ≠ 0 := by
    rintro rfl
    obtain ⟨t, ht⟩ := hspan (killingForm K L) (LieModule.traceForm_lieInvariant K L L)
    exact (IsKilling.killingForm_nondegenerate K L).ne_zero (by simp [ht])
  set eK := TrivialLieModule.equiv K (currentAlgebra K L) K
  -- Each functional `φ` on the coefficients turns `c` into a scalar continuous cocycle, which by
  -- the scalar classification is `t φ • c_Ψ + d₁₂ (f φ)` with `f φ` continuous.
  choose t f _ hcf using fun φ : Module.Dual K (TrivialLieModule K (currentAlgebra K L) Z) ↦
    exists_eq_smul_twoCochainOfBilinear_add_d₁₂ hΨs hspan
      (twoCochainMap_id_mem_continuousTwoCocycle (eK.symm.toLinearMap ∘ₗ φ) hc)
  have hcf_apply (φ) (a b : currentAlgebra K L) :
      φ (c a b) = t φ * residuePairing K L Ψ a b - eK (f φ ⁅a, b⁆) := by
    simpa [eK, sub_eq_add_neg, trivial_lie_zero] using congrArg (fun c' ↦ eK (c' a b)) (hcf φ)
  -- The scalar `t φ` is `φ z` for an explicit vector `z`, read off from the values of `c` on
  -- `(x_{-1}, y_1)` and `(x_0, y_0)`: these pairs have the same bracket, so coboundaries take the
  -- same value on both, while the residue cochain differs by `Ψ(x, y) ≠ 0`.
  obtain ⟨x, y, hxy⟩ : ∃ x y : L, Ψ x y ≠ 0 := by
    by_contra! h
    exact hΨ0 (LinearMap.ext₂ h)
  set a₁ : currentAlgebra K L := HahnSeries.single (-1) 1 ⊗ₜ x
  set b₁ : currentAlgebra K L := HahnSeries.single 1 1 ⊗ₜ y
  set a₀ : currentAlgebra K L := HahnSeries.single 0 1 ⊗ₜ x
  set b₀ : currentAlgebra K L := HahnSeries.single 0 1 ⊗ₜ y
  have hab : ⁅a₁, b₁⁆ = ⁅a₀, b₀⁆ := lie_single_neg_one_eq_lie_single_zero x y
  have hres : residuePairing K L Ψ a₁ b₁ - residuePairing K L Ψ a₀ b₀ = Ψ x y :=
    residuePairing_single_neg_one_sub Ψ x y
  set z := (Ψ x y)⁻¹ • (c a₁ b₁ - c a₀ b₀)
  have ht (φ) : t φ = φ z := by
    have h₁ := hcf_apply φ a₁ b₁
    rw [hab] at h₁
    rw [map_smul, map_sub, h₁, hcf_apply, smul_eq_mul]
    field_simp
    linear_combination -t φ * hres
  -- Hence, for `c' = c - c_Ψ ⊗ z`, every `φ ∘ c'` is a coboundary, and so is `c'` itself because
  -- formal currents are perfect.
  have hperf := derivedSeries_one_eq_top_of_isKilling K L
  set c' := c - twoCochainOfBilinearSMulRight K L Ψ hΨs (TrivialLieModule.equiv K _ Z z)
  obtain ⟨F, hF⟩ := exists_d₁₂_eq_of_forall_dual (derivedSeries_one_eq_top K L hperf) c' fun φ ↦
    ⟨eK.toLinearMap ∘ₗ f φ, fun a b ↦ by simp [c', hcf_apply, ht, eK, mul_comm]⟩
  -- By joint continuity `c'` vanishes on pairs of currents of order at least some `N ≥ 0`, so `F`
  -- vanishes on currents of order at least `2 N`, which are sums of brackets of such pairs.
  obtain ⟨N₁, hN₁⟩ := (mem_continuousTwoCochain_iff_orderSubmodule.mp
    (mem_continuousTwoCocycle_iff.mp hc).1).2
  set N := max N₁ 0
  have hN (a : currentAlgebra K L) (ha : a ∈ orderSubmodule K L N) (b : currentAlgebra K L)
      (hb : b ∈ orderSubmodule K L N) : F ⁅a, b⁆ = 0 := by
    have h₁ := orderSubmodule_antitone K L (le_max_left N₁ 0)
    have h₀ := orderSubmodule_antitone K L (le_max_right N₁ 0)
    have h := congrArg (fun c'' ↦ c'' a b) hF
    simpa [c', trivial_lie_zero, hN₁ a (h₁ ha) b (h₁ hb),
      residuePairing_eq_zero_of_mem_orderSubmodule_zero K L Ψ (h₀ ha) (h₀ hb)] using h
  refine ⟨TrivialLieModule.equiv K _ Z z, F, mem_continuousOneCochain_iff_orderSubmodule.mpr
    ⟨N + N, orderSubmodule_add_le_ker_of_map_lie_eq_zero K L hperf F hN⟩, ?_⟩
  rw [hF]
  exact (add_sub_cancel _ c).symm

/-- **Continuous second cohomology with discrete coefficients is spanned by residue classes.**
Under the hypotheses of `exists_eq_twoCochainOfBilinearSMulRight_add_d₁₂`, the residue class map
with coefficients in any vector space `Z` with trivial action is surjective. -/
theorem residueClassMap_surjective {Ψ : LinearMap.BilinForm K L} (hΨ : Ψ.lieInvariant L)
    (hΨs : Ψ.IsSymm)
    (hspan : ∀ Φ : LinearMap.BilinForm K L, Φ.lieInvariant L → ∃ t : K, Φ = t • Ψ) :
    Function.Surjective (residueClassMap K L Ψ hΨ hΨs (Z := Z)) := by
  intro a
  obtain ⟨c, rfl⟩ := continuousSecondCohomologyMk_surjective a
  obtain ⟨z, f, hf, hc⟩ := exists_eq_twoCochainOfBilinearSMulRight_add_d₁₂ hΨs hspan c.property
  refine ⟨z, ?_⟩
  rw [residueClassMap_apply, continuousSecondCohomologyMk_eq_iff]
  exact ⟨-f, neg_mem hf, by
    simp only [map_neg, AddSubgroupClass.coe_sub, hc]
    abel⟩

variable (Z) in
/-- **Continuous second cohomology of formal currents with discrete coefficients.** Under the
hypotheses of `exists_eq_twoCochainOfBilinearSMulRight_add_d₁₂`, and assuming `Ψ` is nonzero (which
injectivity of the residue class map needs), for every vector space `Z` with
trivial action, of arbitrary dimension, the residue class map `z ↦ [c_Ψ ⊗ z]` is a linear
equivalence from `Z` onto the continuous second cohomology of formal currents with coefficients in
`Z`. For `Z = K` it sends `t` to `t • residueClass` (`residueClassMap_self`). -/
def residueClassEquiv {Ψ : LinearMap.BilinForm K L} (hΨ : Ψ.lieInvariant L)
    (hΨs : Ψ.IsSymm)
    (hspan : ∀ Φ : LinearMap.BilinForm K L, Φ.lieInvariant L → ∃ t : K, Φ = t • Ψ)
    (hΨ0 : Ψ ≠ 0) :
    Z ≃ₗ[K] continuousSecondCohomology K (currentAlgebra K L)
      (TrivialLieModule K (currentAlgebra K L) Z) :=
  LinearEquiv.ofBijective (residueClassMap K L Ψ hΨ hΨs)
    ⟨residueClassMap_injective hΨ hΨs hΨ0, residueClassMap_surjective hΨ hΨs hspan⟩

/-- The residue class equivalence `residueClassEquiv` is given by the residue class map
`residueClassMap`. -/
@[simp]
theorem residueClassEquiv_apply {Ψ : LinearMap.BilinForm K L} (hΨ : Ψ.lieInvariant L)
    (hΨs : Ψ.IsSymm)
    (hspan : ∀ Φ : LinearMap.BilinForm K L, Φ.lieInvariant L → ∃ t : K, Φ = t • Ψ)
    (hΨ0 : Ψ ≠ 0) (z : Z) :
    residueClassEquiv Z hΨ hΨs hspan hΨ0 z = residueClassMap K L Ψ hΨ hΨs z :=
  (rfl)

variable (K L) in
/-- **The continuous second cohomology of the formal loop algebra of a simple Lie algebra is
one-dimensional.** Here `L` is a finite-dimensional Lie algebra over an algebraically closed field
of characteristic zero whose adjoint module is irreducible and whose Killing form is
nondegenerate, for instance a simple Lie algebra; the residue class of the Killing form spans. -/
theorem finrank_continuousSecondCohomology_eq_one [IsAlgClosed K]
    [_root_.LieModule.IsIrreducible K L L] :
    Module.finrank K (continuousSecondCohomology K (currentAlgebra K L)
      (TrivialLieModule K (currentAlgebra K L) K)) = 1 :=
  have _i := _root_.LieModule.nontrivial_of_isIrreducible K L L
  have _j := TauCeti.finite_of_isKilling (R := K) (L := L)
  (residueClassEquiv K (_root_.LieModule.traceForm_lieInvariant K L L)
    (LinearMap.BilinForm.isSymm_iff.mpr (_root_.LieModule.traceForm_isSymm K L L))
    (fun _ hΦ ↦ TauCeti.LieAlgebra.exists_eq_smul_killingForm hΦ)
    (_root_.LieAlgebra.IsKilling.killingForm_nondegenerate K L).ne_zero).finrank_eq.symm.trans
    (Module.finrank_self K)

end Classification

end TauCeti.CurrentAlgebra
