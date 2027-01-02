/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.HeckeAlgebra.Idempotent
public import TauCeti.RepresentationTheory.Continuous.GFinite.Algebraic
import TauCeti.LinearAlgebra.Dual.DoubleDual
import TauCeti.RepresentationTheory.Compact.Character.Isotypic.Skeleton

/-!
# The Hecke algebra of a compact group acts on locally finite representations

Let `ρ` be a continuous locally finite representation of a compact group `G` on a vector space `V`
with no topology (`Representation.IsContinuousGFinite`). A continuous function `a` on `G` acts on
`V` by `a · v = ∫ g, a g • ρ g v`. The integral is understood weakly: `a · v` is the unique vector
with `f (a · v) = ∫ g, a g * f (ρ g v)` for every linear functional `f`. It exists because the orbit
of `v` spans a finite-dimensional space.

Convolution acts as composition, so `V` becomes a module over the Hecke algebra of `G`
(`TauCeti.CompactHeckeAlgebra`). Over an algebraically closed field every vector is fixed by an
idempotent `e_S` attached to a finite set `S` of irreducible types.

## Main definitions

* `Representation.IsContinuousGFinite.integratedAction`: the action of `C(G, 𝕜)` on `V`.
* `Representation.IsContinuousGFinite.heckeAction`: the action of the Hecke algebra on `V`, as a
  homomorphism of non-unital algebras.

## Main statements

* `Representation.IsContinuousGFinite.dual_integratedAction_apply`,
  `Representation.IsContinuousGFinite.integratedAction_apply_eq_iff`: the defining property, and
  that it determines `a · v`.
* `Representation.IsContinuousGFinite.integratedAction_apply_of_intertwines`: along an intertwiner
  from a finite-dimensional normed representation the action is the Bochner integral
  `ContRepresentation.integratedOperator`.
* `Representation.IsContinuousGFinite.map_integratedAction`: naturality in the representation.
* `Representation.IsContinuousGFinite.integratedAction_mem`,
  `Representation.IsContinuousGFinite.heckeAction_mem`: subrepresentations are stable.
* `Representation.IsContinuousGFinite.exists_finiteTypeIdempotent_heckeAction_eq_self`: every vector
  is fixed by some `e_S`.

## References

* D. Flath, *Decomposition of representations into tensor products*, Proc. Sympos. Pure Math. 33.1
  (1979), 179–183, §3.
* A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  University Press (1995), Chapter I.
-/

public section

open MeasureTheory TauCeti ContRepresentation

namespace Representation.IsContinuousGFinite

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
  {ρ : Representation 𝕜 G V} {σ : Representation 𝕜 G W}

/-- Along an intertwiner `T` from a finite-dimensional normed representation `π`, the vector
`T (π(a) x)` is the weak integral of `a g • ρ g (T x)`. -/
private theorem dual_map_integratedOperator {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [NormedSpace ℝ E] [SMulCommClass ℝ 𝕜 E] {π : ContRepresentation 𝕜 G E}
    (hπ : Continuous π) {T : E →ₗ[𝕜] V} (hT : ∀ g x, T (π g x) = ρ g (T x)) (a : C(G, 𝕜)) (x : E)
    (f : Module.Dual 𝕜 V) :
    f (T (π.integratedOperator hπ a x)) = ∫ g, a g * f (ρ g (T x)) ∂haarProb G := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  have hint : Integrable (fun g ↦ a g • π g x) (haarProb G) :=
    integrable_continuousMap G ⟨fun g ↦ a g • π g x, by fun_prop⟩
  have h := (LinearMap.toContinuousLinearMap (f ∘ₗ T)).integral_comp_comm hint
  rw [integratedOperator_apply]
  simpa [hT] using h.symm

/-- The weak integral of `a g • ρ g v` exists. -/
private theorem exists_dual_apply_eq (hρ : ρ.IsContinuousGFinite) (a : C(G, 𝕜)) (v : V) :
    ∃ u : V, ∀ f : Module.Dual 𝕜 V, f u = ∫ g, a g * f (ρ g v) ∂haarProb G := by
  obtain ⟨n, π, hπ, T, hT, x, rfl⟩ := hρ.exists_model v
  exact ⟨_, dual_map_integratedOperator hπ hT a x⟩

private theorem integrable_dual_apply (hρ : ρ.IsContinuousGFinite) (a : C(G, 𝕜)) (v : V)
    (f : Module.Dual 𝕜 V) : Integrable (fun g ↦ a g * f (ρ g v)) (haarProb G) :=
  integrable_continuousMap G ⟨_, a.continuous.mul (hρ.continuous_dual_apply f v)⟩

/-- **The integrated action** `a · v = ∫ g, a g • ρ g v` of `C(G, 𝕜)` on a continuous locally finite
representation of a compact group. The integral is characterized by its pairing with linear
functionals, `Representation.IsContinuousGFinite.integratedAction_apply_eq_iff`. -/
noncomputable def integratedAction (hρ : ρ.IsContinuousGFinite) :
    C(G, 𝕜) →ₗ[𝕜] Module.End 𝕜 V :=
  LinearMap.mk₂ 𝕜 (fun a v ↦ Module.Dual.vectorOfPairings (hρ.exists_dual_apply_eq a v))
    (fun a b v ↦ (Module.Dual.vectorOfPairings_eq_iff _).2 fun f ↦ by
      simp [add_mul,
        integral_add (hρ.integrable_dual_apply a v f) (hρ.integrable_dual_apply b v f)])
    (fun c a v ↦ (Module.Dual.vectorOfPairings_eq_iff _).2 fun f ↦ by
      simp [mul_assoc, integral_const_mul])
    (fun a v w ↦ (Module.Dual.vectorOfPairings_eq_iff _).2 fun f ↦ by
      simp [mul_add,
        integral_add (hρ.integrable_dual_apply a v f) (hρ.integrable_dual_apply a w f)])
    (fun c a v ↦ (Module.Dual.vectorOfPairings_eq_iff _).2 fun f ↦ by
      simp [mul_left_comm _ c, integral_const_mul])

/-- **The integrated action is the weak integral** of `a g • ρ g v`. -/
theorem dual_integratedAction_apply (hρ : ρ.IsContinuousGFinite) (a : C(G, 𝕜)) (v : V)
    (f : Module.Dual 𝕜 V) :
    f (hρ.integratedAction a v) = ∫ g, a g * f (ρ g v) ∂haarProb G := by
  rw [integratedAction, LinearMap.mk₂_apply, Module.Dual.apply_vectorOfPairings]

/-- **The integrated action is characterized by its pairings** with linear functionals: `a · v` is
the only vector `u` with `f u = ∫ g, a g * f (ρ g v)` for every `f`. -/
theorem integratedAction_apply_eq_iff (hρ : ρ.IsContinuousGFinite) {a : C(G, 𝕜)} {v u : V} :
    hρ.integratedAction a v = u ↔
      ∀ f : Module.Dual 𝕜 V, f u = ∫ g, a g * f (ρ g v) ∂haarProb G := by
  rw [integratedAction, LinearMap.mk₂_apply, Module.Dual.vectorOfPairings_eq_iff]

/-- **The integrated action on a finite-dimensional model** is the operator-valued Bochner integral:
`a · T x = T (π(a) x)` for `T` intertwining `π` with `ρ`. -/
theorem integratedAction_apply_of_intertwines (hρ : ρ.IsContinuousGFinite) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [NormedSpace ℝ E]
    [SMulCommClass ℝ 𝕜 E] {π : ContRepresentation 𝕜 G E} (hπ : Continuous π) {T : E →ₗ[𝕜] V}
    (hT : ∀ g x, T (π g x) = ρ g (T x)) (a : C(G, 𝕜)) (x : E) :
    hρ.integratedAction a (T x) = T (π.integratedOperator hπ a x) :=
  hρ.integratedAction_apply_eq_iff.2 (dual_map_integratedOperator hπ hT a x)

/-- **Naturality**: intertwiners commute with the integrated action. -/
theorem map_integratedAction (hρ : ρ.IsContinuousGFinite) (hσ : σ.IsContinuousGFinite)
    (φ : ρ.IntertwiningMap σ) (a : C(G, 𝕜)) (v : V) :
    φ (hρ.integratedAction a v) = hσ.integratedAction a (φ v) :=
  .symm <| hσ.integratedAction_apply_eq_iff.2 fun f ↦ by
    simpa [φ.isIntertwining] using hρ.dual_integratedAction_apply a v (f ∘ₗ φ.toLinearMap)

/-- The integrated action preserves subrepresentations. -/
theorem integratedAction_mem (hρ : ρ.IsContinuousGFinite) (S : Subrepresentation ρ) (a : C(G, 𝕜))
    {v : V} (hv : v ∈ S) : hρ.integratedAction a v ∈ S := by
  have h := (hρ.subrepresentation S).map_integratedAction hρ S.subtype a ⟨v, hv⟩
  simp only [Subrepresentation.coe_subtype] at h
  exact h ▸ SetLike.coe_mem _

/-- **Convolution acts as composition.** -/
theorem integratedAction_convolutionCLM_toLp (hρ : ρ.IsContinuousGFinite) (a b : C(G, 𝕜)) :
    hρ.integratedAction (convolutionCLM a (ContinuousMap.toLp 2 (haarProb G) 𝕜 b)) =
      hρ.integratedAction a * hρ.integratedAction b := by
  ext v
  obtain ⟨n, π, hπ, T, hT, x, rfl⟩ := hρ.exists_model v
  simp only [mul_apply_eq_comp, hρ.integratedAction_apply_of_intertwines hπ hT,
    integratedOperator_convolutionCLM_toLp, ContinuousLinearMap.comp_apply]

/-- A class function acts by a `G`-equivariant operator. -/
theorem integratedAction_apply_comm_of_forall_conj (hρ : ρ.IsContinuousGFinite) {a : C(G, 𝕜)}
    (ha : ∀ g h, a (h * g * h⁻¹) = a g) (g : G) (v : V) :
    hρ.integratedAction a (ρ g v) = ρ g (hρ.integratedAction a v) := by
  obtain ⟨n, π, hπ, T, hT, x, rfl⟩ := hρ.exists_model v
  rw [← hT, hρ.integratedAction_apply_of_intertwines hπ hT,
    hρ.integratedAction_apply_of_intertwines hπ hT, ← hT]
  simpa only [ContinuousLinearMap.comp_apply] using
    congr(T ($(integratedOperator_comp π hπ ha g) x))

/-! ### The action of the Hecke algebra -/

/-- **The action of the Hecke algebra of a compact group** on a continuous locally finite
representation, `a · v = ∫ g, a g • ρ g v`. -/
noncomputable def heckeAction (hρ : ρ.IsContinuousGFinite) :
    CompactHeckeAlgebra 𝕜 G →ₙₐ[𝕜] Module.End 𝕜 V where
  toFun a := hρ.integratedAction (a.toContinuousMap 𝕜 G)
  map_smul' c a := by simp
  map_zero' := by simp
  map_add' a b := by simp
  map_mul' a b := by
    rw [CompactHeckeAlgebra.toContinuousMap_mul, integratedAction_convolutionCLM_toLp]

/-- The action of the Hecke algebra is the integrated action of the underlying continuous functions.
This is not a `simp` lemma: `heckeAction` is multiplicative, `integratedAction` is only linear. -/
theorem heckeAction_eq_integratedAction (hρ : ρ.IsContinuousGFinite)
    (a : CompactHeckeAlgebra 𝕜 G) :
    hρ.heckeAction a = hρ.integratedAction (CompactHeckeAlgebra.toContinuousMap 𝕜 G a) :=
  (rfl)

/-- The action of the Hecke algebra is the weak integral of `a g • ρ g v`. -/
theorem dual_heckeAction_apply (hρ : ρ.IsContinuousGFinite) (a : CompactHeckeAlgebra 𝕜 G) (v : V)
    (f : Module.Dual 𝕜 V) :
    f (hρ.heckeAction a v) = ∫ g, a g * f (ρ g v) ∂haarProb G := by
  simp [heckeAction_eq_integratedAction, dual_integratedAction_apply]

/-- The vector `a · v` is the only `u` with `f u = ∫ g, a g * f (ρ g v)` for every linear
functional `f`. -/
theorem heckeAction_apply_eq_iff (hρ : ρ.IsContinuousGFinite) {a : CompactHeckeAlgebra 𝕜 G}
    {v u : V} :
    hρ.heckeAction a v = u ↔
      ∀ f : Module.Dual 𝕜 V, f u = ∫ g, a g * f (ρ g v) ∂haarProb G := by
  simp only [heckeAction_eq_integratedAction, integratedAction_apply_eq_iff,
    CompactHeckeAlgebra.coe_toContinuousMap]

/-- Intertwiners commute with the action of the Hecke algebra. -/
theorem map_heckeAction (hρ : ρ.IsContinuousGFinite) (hσ : σ.IsContinuousGFinite)
    (φ : ρ.IntertwiningMap σ) (a : CompactHeckeAlgebra 𝕜 G) (v : V) :
    φ (hρ.heckeAction a v) = hσ.heckeAction a (φ v) := by
  simpa only [heckeAction_eq_integratedAction] using hρ.map_integratedAction hσ φ _ v

/-- The action of the Hecke algebra preserves subrepresentations. -/
theorem heckeAction_mem (hρ : ρ.IsContinuousGFinite) (S : Subrepresentation ρ)
    (a : CompactHeckeAlgebra 𝕜 G) {v : V} (hv : v ∈ S) : hρ.heckeAction a v ∈ S := by
  rw [heckeAction_eq_integratedAction]
  exact hρ.integratedAction_mem S _ hv

/-- A class function in the Hecke algebra, such as `e_σ`, acts by a `G`-equivariant operator. -/
theorem heckeAction_apply_comm_of_forall_conj (hρ : ρ.IsContinuousGFinite)
    {a : CompactHeckeAlgebra 𝕜 G} (ha : ∀ g h, a (h * g * h⁻¹) = a g) (g : G) (v : V) :
    hρ.heckeAction a (ρ g v) = ρ g (hρ.heckeAction a v) := by
  rw [heckeAction_eq_integratedAction]
  exact hρ.integratedAction_apply_comm_of_forall_conj
    (by simpa only [CompactHeckeAlgebra.coe_toContinuousMap] using ha) g v

/-- **Every vector is fixed by some `e_S`**: over an algebraically closed field, for a skeleton of
the unitary dual, each vector of a continuous locally finite representation is fixed by the
idempotent of a finite set of types. -/
theorem exists_finiteTypeIdempotent_heckeAction_eq_self [IsAlgClosed 𝕜]
    (hρ : ρ.IsContinuousGFinite) {ι : Type*} {models : ι → IrrepModel 𝕜 G}
    (h : IsIrrepSkeleton models) (v : V) :
    ∃ S, hρ.heckeAction (CompactHeckeAlgebra.finiteTypeIdempotent models S) v = v := by
  refine CompactHeckeAlgebra.exists_finiteTypeIdempotent_apply_eq_self_of_mem_iSup
    hρ.heckeAction ?_
  obtain ⟨n, π, hπ, T, hT, x, rfl⟩ := hρ.exists_model v
  have hx : x ∈ ⨆ i, LinearMap.range ((isotypicProjector π hπ (models i).rep
      (models i).continuous_rep).toContinuousLinearMap :
        EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) := by
    rw [iSup_range_isotypicProjector_eq_top π hπ h]
    exact Submodule.mem_top
  refine (Submodule.map_iSup _ _).le.trans (iSup_mono fun i ↦ ?_)
    (Submodule.mem_map_of_mem (f := T) hx)
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
  exact ⟨T y, by simp [heckeAction_eq_integratedAction,
    hρ.integratedAction_apply_of_intertwines hπ hT]⟩

end Representation.IsContinuousGFinite
