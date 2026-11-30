/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.AlexanderSpanier.Circle
public import TauCeti.AlgebraicTopology.AlexanderSpanier.Flow
public import TauCeti.Dynamics.Flow.ExitTime.Cohomology
import TauCeti.Dynamics.Flow.OmegaLimit

/-!
# Counting rest points in an isolating block by cup length

Let `ϕ` be a flow of `ℝ` on a Hausdorff uniform space `α`, for instance a metric space, and let
`P ⊆ α` be a nonempty compact set on which the exit time of `ϕ` (`Flow.exitTime`) is continuous,
with exit set `L`, the points of `P` of exit time zero. Suppose that cup product with a relative
class `u ∈ H^K(P, L; Λ)` of Alexander–Spanier cohomology is injective on `Hⁿ(P; Λ)` in every
degree `n`, for nonzero coefficients `Λ`, and that a function `W` continuous on the maximal
invariant subset `S = Inv(P) = {x | ∀ t, ϕ t x ∈ P}` strictly decreases along every nonconstant
orbit in `S`. Then the flow has at least `cl(H*(P; Λ)) + 1` rest points in `P`, where `cl` is the
cup length (`Flow.cupLength_add_one_le_encard_setOf_mem_and_forall_apply_eq`). This is the
topological count of Conley and Zehnder, by which they find critical points of the action
functional of a Hamiltonian system inside a compact isolating block of its cut-off gradient flow.

It combines two results.

* **The injectivity lemma** (`Flow.injective_cohomologyMap_subtypeVal_setOf_forall_apply_mem`):
  restriction `H*(P; Λ) → H*(S; Λ)` is injective. Restriction preserves cup products, so the cup
  length of `S` is at least that of `P`
  (`TauCeti.AlexanderSpanier.cupLength_le_cupLength_of_injective`), and in degree zero the unit
  class of `P` survives on `S`, so `S` is nonempty
  (`TauCeti.AlexanderSpanier.cohomologyOne_ne_zero_iff`).
* **The cup-length bound** (`Flow.cupLength_add_one_le_encard`): the flow restricted to the
  nonempty compact invariant set `S`, with the Lyapunov function `W`, has at least
  `cl(H*(S; Λ)) + 1` rest points.

Neither nonzero coefficients nor a nonempty `P` can be dropped. For `P = ∅` the cup hypothesis
holds and there is no rest point. The flow `(x, y) ↦ (x, y + t)` on the cylinder `(ℝ / ℤ) × ℝ`
leaves the annulus `P = (ℝ / ℤ) × [0, 1]` through its upper circle, with continuous exit time
`1 - y`, so the maximal invariant subset of `P` is empty and the flow has no rest point in `P`;
with coefficients in the zero ring every cohomology group vanishes and the cup hypothesis holds.

A map `f : P → ℝ / pℤ` with nonzero angle class `[f] ∈ H¹(P; ℝ)`
(`TauCeti.AlexanderSpanier.angleClass`), for instance a map with a continuous section
(`TauCeti.AlexanderSpanier.angleClass_ne_zero_of_comp_eq_id`), gives cup length at least one, hence
**two rest points** in `P`
(`Flow.two_le_encard_setOf_mem_and_forall_apply_eq_of_angleClass_ne_zero`). In the
generating-function proof of the Poincaré–Birkhoff theorem the block is homotopy equivalent to the
product of a circle with a cube, relative to the product of the circle with the boundary of the
cube, and this count gives two critical points of the action functional.

## Main results

* `Flow.cupLength_add_one_le_encard_setOf_mem_and_forall_apply_eq`: a gradient-like flow has at
  least `cl(H*(P; Λ)) + 1` rest points in a block `P` whose cohomology embeds by cup product with
  a relative class into that of the pair `(P, L)`.
* `Flow.two_le_encard_setOf_mem_and_forall_apply_eq_of_angleClass_ne_zero`: when moreover some
  map of `P` to a circle has nonzero angle class, the flow has two distinct rest points in `P`.

## References

* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
-/

public section

open CategoryTheory Set TauCeti.AlexanderSpanier

universe w u v

namespace Flow

variable {α : Type u} [UniformSpace α] [T2Space α] {ϕ : Flow ℝ α} {P : Set α}

/-- **The injectivity lemma, on the maximal invariant subset of `α`.** Restriction from `P` to the
maximal invariant subset `{x | ∀ t, ϕ t x ∈ P}`, a subset of `α`, is injective on `Hⁿ(P; Λ)` under
the hypotheses of `Flow.injective_cohomologyMap_subtypeVal_setOf_forall_apply_mem`, which states it
for the same set seen as a subset of `P`. -/
private theorem injective_cohomologyMap_inclusion_setOf_forall_apply_mem {R : Type w}
    [CommRing R] {Λ : Type v} [Ring Λ] [Algebra R Λ] (hP : IsCompact P)
    (hτ : ContinuousOn (ϕ.exitTime P) P) {L : Set P} (hL : ∀ x : P, x ∈ L ↔ ϕ.exitTime P x = 0)
    {n K : ℕ} (u : relativeCohomology R Λ L K)
    (hu : Function.Injective fun v : cohomology R P Λ n ↦
      relativeCohomologyCup R Λ L n K (n + K) rfl v u) :
    Function.Injective (cohomologyMap R Λ
      (ContinuousMap.inclusion (setOf_forall_apply_mem_subset (ϕ := ϕ) (P := P))) n).hom := by
  -- The two copies of the maximal invariant subset, in `α` and in `P`, are homeomorphic.
  let S : Set α := {x | ∀ t, ϕ t x ∈ P}
  let S' : Set P := {x | ∀ t, ϕ t x ∈ P}
  let e : C(S, S') :=
    ⟨fun x ↦ ⟨⟨x, setOf_forall_apply_mem_subset x.property⟩, x.property⟩, by fun_prop⟩
  let e' : C(S', S) := ⟨fun x ↦ ⟨x, x.property⟩, by fun_prop⟩
  have he : (cohomologyMap R Λ e n ≫ cohomologyMap R Λ e' n) = 𝟙 _ := by
    rw [← cohomologyMap_comp, ← cohomologyMap_id]
    exact congrArg (cohomologyMap R Λ · n) (ContinuousMap.ext fun _ ↦ rfl)
  have hinj : Function.Injective (cohomologyMap R Λ e n).hom :=
    Function.LeftInverse.injective (g := (cohomologyMap R Λ e' n).hom) fun c ↦ by
      rw [← ConcreteCategory.comp_apply, he, CategoryTheory.id_apply]
  have hfac : ContinuousMap.inclusion (setOf_forall_apply_mem_subset (ϕ := ϕ) (P := P)) =
      (ContinuousMap.subtypeVal S').comp e :=
    ContinuousMap.ext fun _ ↦ rfl
  rw [hfac, cohomologyMap_comp, ModuleCat.hom_comp, LinearMap.coe_comp]
  exact hinj.comp (injective_cohomologyMap_subtypeVal_setOf_forall_apply_mem hP hτ hL u hu)

/-- **The Conley–Zehnder count of rest points.** Let `P` be a nonempty compact subset of a
Hausdorff uniform space, for instance of a metric space, on which the exit time of a flow is
continuous, and let `L` be the set of points of `P` of exit time zero. Suppose that cup product
with a class `u ∈ H^K(P, L; Λ)` is injective on `Hⁿ(P; Λ)` for every `n`, for nonzero coefficients
`Λ`, and that a function `W` continuous on the maximal invariant subset of `P` strictly decreases
along every nonconstant orbit in it. Then the flow has at least `cl(H*(P; Λ)) + 1` rest points in
`P`, for the cup length `cl` of Alexander–Spanier cohomology. -/
theorem cupLength_add_one_le_encard_setOf_mem_and_forall_apply_eq {R : Type w} [CommRing R]
    {Λ : Type v} [Ring Λ] [Algebra R Λ] [Nontrivial Λ] (hP : IsCompact P) (hPne : P.Nonempty)
    (hτ : ContinuousOn (ϕ.exitTime P) P) {L : Set P} (hL : ∀ x : P, x ∈ L ↔ ϕ.exitTime P x = 0)
    {K : ℕ} (u : relativeCohomology R Λ L K)
    (hu : ∀ n, Function.Injective fun v : cohomology R P Λ n ↦
      relativeCohomologyCup R Λ L n K (n + K) rfl v u)
    {W : α → ℝ} (hWc : ContinuousOn W {x | ∀ t, ϕ t x ∈ P})
    (hW : ∀ x, (∀ t, ϕ t x ∈ P) → ∀ t, 0 < t → ϕ t x ≠ x → W (ϕ t x) < W x) :
    cupLength R P Λ + 1 ≤ {x ∈ P | ∀ t, ϕ t x = x}.encard := by
  set S : Set α := {x | ∀ t, ϕ t x ∈ P}
  have hSP : S ⊆ P := setOf_forall_apply_mem_subset
  have hS : IsInvariant ϕ S := isInvariant_setOf_forall_apply_mem
  have : CompactSpace S := isCompact_iff_compactSpace.1
    (hP.of_isClosed_subset (isClosed_setOf_forall_apply_mem hP.isClosed) hSP)
  let ι : C(S, P) := ContinuousMap.inclusion hSP
  have hinj (n : ℕ) : Function.Injective (cohomologyMap R Λ ι n).hom :=
    injective_cohomologyMap_inclusion_setOf_forall_apply_mem hP hτ hL u (hu n)
  -- The unit class of the nonempty set `P` survives on `S`, so `S` is nonempty.
  have : Nonempty S := by
    have : Nonempty P := hPne.to_subtype
    rw [← cohomologyOne_ne_zero_iff (R := R) (Λ := Λ), ← cohomologyMap_cohomologyOne ι]
    exact (map_ne_zero_iff _ (hinj 0)).2 (cohomologyOne_ne_zero_iff.2 ‹_›)
  -- The cup-length bound for the flow on `S`, with rest points sent injectively into `P`.
  calc cupLength R P Λ + 1 ≤ cupLength R S Λ + 1 := by
        gcongr
        exact cupLength_le_cupLength_of_injective ι hinj
    _ ≤ {x | ∀ t, ϕ.restrict hS t x = x}.encard :=
        cupLength_add_one_le_encard (R := R) (Λ := Λ) hWc.domRestrict fun (x : S) t ht hne ↦
          hW x x.property t ht fun h ↦ hne (Subtype.ext h)
    _ = (Subtype.val '' {x | ∀ t, ϕ.restrict hS t x = x}).encard :=
        (Subtype.val_injective.injOn.encard_image).symm
    _ ≤ {x ∈ P | ∀ t, ϕ t x = x}.encard := by
        refine encard_le_encard ?_
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨hSP x.property, fun t ↦ congrArg Subtype.val (hx t)⟩

/-- **Two rest points in an isolating block over a circle.** Under the hypotheses of
`Flow.cupLength_add_one_le_encard_setOf_mem_and_forall_apply_eq` with real coefficients, if some
continuous map `f : P → ℝ / pℤ` has nonzero angle class `[f] ∈ H¹(P; ℝ)`, then the flow has at
least two rest points in `P`. -/
theorem two_le_encard_setOf_mem_and_forall_apply_eq_of_angleClass_ne_zero {R : Type w}
    [CommRing R] [Algebra R ℝ] (hP : IsCompact P) (hPne : P.Nonempty)
    (hτ : ContinuousOn (ϕ.exitTime P) P) {L : Set P} (hL : ∀ x : P, x ∈ L ↔ ϕ.exitTime P x = 0)
    {K : ℕ} (u : relativeCohomology R ℝ L K)
    (hu : ∀ n, Function.Injective fun v : cohomology R P ℝ n ↦
      relativeCohomologyCup R ℝ L n K (n + K) rfl v u)
    {W : α → ℝ} (hWc : ContinuousOn W {x | ∀ t, ϕ t x ∈ P})
    (hW : ∀ x, (∀ t, ϕ t x ∈ P) → ∀ t, 0 < t → ϕ t x ≠ x → W (ϕ t x) < W x)
    {p : ℝ} [Fact (0 < p)] {f : C(P, AddCircle p)} (hf : angleClass R f ≠ 0) :
    2 ≤ {x ∈ P | ∀ t, ϕ t x = x}.encard :=
  calc (2 : ℕ∞) = 1 + 1 := by norm_num
    _ ≤ cupLength R P ℝ + 1 := by
        gcongr
        exact one_le_cupLength_of_ne_zero one_ne_zero hf
    _ ≤ _ := cupLength_add_one_le_encard_setOf_mem_and_forall_apply_eq hP hPne hτ hL u hu hWc hW

end Flow
