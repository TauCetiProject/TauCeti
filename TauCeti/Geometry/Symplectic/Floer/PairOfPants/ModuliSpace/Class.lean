/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.ThricePuncturedSphere.Class
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace

/-!
# The class of a Floer pair of pants relative to caps of its orbits

Let `u` be a Floer pair of pants (`TauCeti.SmoothTwoForm.IsFloerPairOfPants`) whose asymptotic loops
are contractible one-periodic orbits `x_q`, with cap classes `κ_q`. The class of `u` relative to the
`κ_q` is the class of the period group by which the cap class glued from `κ_0` and `κ_1` along `u`
differs from `κ_∞`. Its area enters the energy of `u`
(`IsFloerPairOfPants.setIntegral_floerEnergyDensity_eq_action_add_action_sub_action`), and its first
Chern number enters the index of the linearized operator at `u`
(`IsFloerPairOfPants.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq`), both in the
namespace `TauCeti.SmoothTwoForm`.

The Floer equation plays no role in this: the class is that of the underlying map
(`TauCeti.Floer.pairOfPantsClass`), and its laws are those proved for maps in
`TauCeti.Geometry.Symplectic.Floer.Cap.ThricePuncturedSphere.Class`.

## Main definitions

* `TauCeti.SmoothTwoForm.IsFloerPairOfPants.productClass`: the class of a Floer pair of pants
  relative to cap classes of its asymptotic orbits.
* `TauCeti.SmoothTwoForm.floerPairOfPantsClassSpace`: the moduli space of Floer pairs of pants with
  fixed orbits and class, a subspace of `C(S, M)`.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsFloerPairOfPants.tendsto_input` and `IsFloerPairOfPants.tendsto_output`: the convergence of the
  ends to the loops of the orbits, in the end charts.
* `IsFloerPairOfPants.productClass_eq_pairOfPantsClass`: the class is that of the underlying map.
* `IsFloerPairOfPants.productClass_eq_zero_iff`: when the class vanishes.
* `IsFloerPairOfPants.productClass_congr`: the class depends only on the values of the map on `S`.
* `iUnion_floerPairOfPantsClassSpace` and `pairwise_disjoint_floerPairOfPantsClassSpace`: the moduli
  space of all classes is the disjoint union of those of the single classes.
* `IsFloerPairOfPants.productClass_eq_productClass`: the comparison with
  `TauCeti.Floer.productClass`.
* `IsFloerPairOfPants.productClass_update_zero`, `IsFloerPairOfPants.productClass_update_one` and
  `IsFloerPairOfPants.productClass_update_inf`: the recapping laws at one end.
* `IsFloerPairOfPants.productClass_vadd`: the recapping law at all ends together.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  capped orbits and the class of a pair of pants.
-/

public section

open Filter Function Set Topology TauCeti.ThricePuncturedSphere AlgebraicTopology HomotopyGroup
open scoped Manifold

/-! ### The class of a Floer pair of pants -/

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} {M : Type} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {u : ℝ × ℝ → M} {X : Puncture → ℝ → (x : M) → TangentSpace I x}
  {x : ∀ q, contractiblePeriodicSolutions (X q) 1}

/-- Along an input end, a Floer pair of pants converges to the loop of its orbit. -/
theorem IsFloerPairOfPants.tendsto_input
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u) {q : Puncture}
    (hq : q ≠ .inf) (t : unitInterval) :
    Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x q) t)) := by
  simpa only [orbitLoop_apply] using
    (tendsto_endChart_of_tendsto_positiveEndChart hu.tendsto).1 q hq t

/-- Along the output end, a Floer pair of pants converges to the loop of its orbit. -/
theorem IsFloerPairOfPants.tendsto_output
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u) (t : unitInterval) :
    Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x .inf) t)) := by
  simpa only [orbitLoop_apply] using (tendsto_endChart_of_tendsto_positiveEndChart hu.tendsto).2 t

/-- **The class of a Floer pair of pants** relative to cap classes `κ_q` of its asymptotic orbits:
the class `TauCeti.Floer.pairOfPantsClass` of the map, by which the cap class of `x_∞` glued from
`κ_0` and `κ_1` along `u` differs from `κ_∞`. -/
noncomputable def IsFloerPairOfPants.productClass
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) : SphericalPeriodGroup a c :=
  pairOfPantsClass hu.contMDiffOn_one.continuousOn (fun _ ↦ hu.tendsto_input) hu.tendsto_output κ

/-- The class of a Floer pair of pants is the class `TauCeti.Floer.pairOfPantsClass` of the map. -/
theorem IsFloerPairOfPants.productClass_eq_pairOfPantsClass
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) :
    hu.productClass κ = pairOfPantsClass hu.contMDiffOn_one.continuousOn
      (fun _ ↦ hu.tendsto_input) hu.tendsto_output κ :=
  (rfl)

/-- The class of a Floer pair of pants in terms of the cap class glued along it. -/
theorem IsFloerPairOfPants.productClass_def
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) :
    hu.productClass κ = SphericalCapClass.pairOfPantsGlue hu.contMDiffOn_one.continuousOn
      (hu.tendsto_input (by decide)) (hu.tendsto_input (by decide)) hu.tendsto_output
      (OrbitCapClass.toSphericalCapClass (κ .zero)) (OrbitCapClass.toSphericalCapClass (κ .one)) -ᵥ
        OrbitCapClass.toSphericalCapClass (κ .inf) :=
  pairOfPantsClass_def ..

/-- The class of a Floer pair of pants vanishes exactly when the cap class glued from `κ_0` and
`κ_1` along it is `κ_∞`. -/
@[simp]
theorem IsFloerPairOfPants.productClass_eq_zero_iff
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) :
    hu.productClass κ = 0 ↔ SphericalCapClass.pairOfPantsGlue hu.contMDiffOn_one.continuousOn
      (hu.tendsto_input (by decide)) (hu.tendsto_input (by decide)) hu.tendsto_output
      (OrbitCapClass.toSphericalCapClass (κ .zero)) (OrbitCapClass.toSphericalCapClass (κ .one)) =
        OrbitCapClass.toSphericalCapClass (κ .inf) :=
  pairOfPantsClass_eq_zero_iff ..

/-- **The class of a Floer pair of pants depends only on its values on `S`.** -/
theorem IsFloerPairOfPants.productClass_congr {u' : ℝ × ℝ → M}
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (hu' : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u')
    (h : EqOn u u' thricePuncturedSphereReal) (κ : ∀ q, OrbitCapClass a c (x q)) :
    hu.productClass κ = hu'.productClass κ :=
  pairOfPantsClass_congr _ _ _ κ _ _ _ h

/-! ### The moduli space of a class -/

section ClassSpace

/-- The **moduli space of Floer pairs of pants of class `A`**: the continuous maps `S → M` which are
Floer pairs of pants with contractible orbits `x_q`, and of class `A` relative to the cap classes
`κ_q` of the orbits, with the topology of `C(S, M)`. -/
def floerPairOfPantsClassSpace (σ : SmoothTwoForm I M) (K : ℂ → M → ℂ →L[ℝ] ℝ)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (κ : ∀ q, OrbitCapClass a c (x q)) (A : SphericalPeriodGroup a c) :
    Set C(thricePuncturedSphereReal, M) :=
  {f | ∃ (u : ℝ × ℝ → M)
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u),
    hu.productClass κ = A ∧ ∀ z, f z = u z}

variable {κ : ∀ q, OrbitCapClass a c (x q)} {A : SphericalPeriodGroup a c}
  {f : C(thricePuncturedSphereReal, M)}

@[simp]
theorem mem_floerPairOfPantsClassSpace : f ∈ floerPairOfPantsClassSpace σ K J κ A ↔
    ∃ (u : ℝ × ℝ → M) (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u),
      hu.productClass κ = A ∧ ∀ z, f z = u z :=
  Iff.rfl

/-- The restriction to `S` of a Floer pair of pants `u` lies in the moduli space of class `A`
exactly when `u` has the class `A`. -/
theorem mem_floerPairOfPantsClassSpace_iff_of_forall_apply_eq (h : ∀ z, f z = u z)
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u) :
    f ∈ floerPairOfPantsClassSpace σ K J κ A ↔ hu.productClass κ = A :=
  ⟨fun ⟨_, hv, hvA, hfv⟩ ↦ (hu.productClass_congr hv (fun z hz ↦
    (h ⟨z, hz⟩).symm.trans (hfv ⟨z, hz⟩)) κ).trans hvA, fun hA ↦ ⟨u, hu, hA, h⟩⟩

variable (σ K J κ) in
/-- The moduli spaces of different classes are disjoint. -/
theorem pairwise_disjoint_floerPairOfPantsClassSpace :
    Pairwise (Disjoint on floerPairOfPantsClassSpace σ K J κ) := fun _ _ hA ↦
  disjoint_left.2 fun _ ⟨_, hu, huA, h⟩ hf ↦
    hA (huA.symm.trans ((mem_floerPairOfPantsClassSpace_iff_of_forall_apply_eq h hu).1 hf))

variable (σ K J κ) in
/-- The moduli spaces of the different classes make up the moduli space of all Floer pairs of pants
with the given orbits. -/
theorem iUnion_floerPairOfPantsClassSpace : ⋃ A, floerPairOfPantsClassSpace σ K J κ A =
    floerPairOfPantsSpace σ K J fun q t ↦ (x q).val (q.endSign * t) := by
  ext f
  simp only [mem_iUnion, mem_floerPairOfPantsClassSpace, mem_floerPairOfPantsSpace]
  exact ⟨fun ⟨_, u, hu, _, h⟩ ↦ ⟨u, hu, h⟩, fun ⟨u, hu, h⟩ ↦ ⟨_, u, hu, rfl, h⟩⟩

end ClassSpace

/-! ### Recapping -/

variable [PathConnectedSpace M]

/-- On a path-connected manifold, where the cap classes of an orbit form a torsor, the class of a
Floer pair of pants is `TauCeti.Floer.productClass` of the gluing map of orbit cap classes along
its seamed pair of pants, so the laws of that class apply to it. -/
theorem IsFloerPairOfPants.productClass_eq_productClass
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) :
    hu.productClass κ = Floer.productClass
      (OrbitCapClass.pantsGlue
        (pairOfPantsSeam hu.contMDiffOn_one.continuousOn (by decide)
          (hu.tendsto_input (by decide)) hu.tendsto_output)
        (pairOfPantsSeam hu.contMDiffOn_one.continuousOn (by decide)
          (hu.tendsto_input (by decide)) hu.tendsto_output)
        (pairOfPantsHom hu.contMDiffOn_one.continuousOn (hu.tendsto_input (by decide))
          (hu.tendsto_input (by decide)) hu.tendsto_output))
      (κ .zero) (κ .one) (κ .inf) :=
  pairOfPantsClass_eq_productClass ..

/-- Recapping the first input orbit by a class `B` of the period group subtracts `B` from the class
of a Floer pair of pants. -/
@[simp]
theorem IsFloerPairOfPants.productClass_update_zero
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) (B : SphericalPeriodGroup a c) :
    hu.productClass (Function.update κ .zero (B +ᵥ κ .zero)) = hu.productClass κ - B :=
  pairOfPantsClass_update_zero ..

/-- Recapping the second input orbit by a class `B` of the period group subtracts `B` from the
class of a Floer pair of pants. -/
@[simp]
theorem IsFloerPairOfPants.productClass_update_one
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) (B : SphericalPeriodGroup a c) :
    hu.productClass (Function.update κ .one (B +ᵥ κ .one)) = hu.productClass κ - B :=
  pairOfPantsClass_update_one ..

/-- Recapping the output orbit by a class `B` of the period group adds `B` to the class of a Floer
pair of pants. -/
@[simp]
theorem IsFloerPairOfPants.productClass_update_inf
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) (B : SphericalPeriodGroup a c) :
    hu.productClass (Function.update κ .inf (B +ᵥ κ .inf)) = hu.productClass κ + B :=
  pairOfPantsClass_update_inf ..

/-- **The recapping law.** Recapping the orbits by classes `B_q` of the period group changes the
class of a Floer pair of pants by `B_∞ - B_0 - B_1`. -/
@[simp]
theorem IsFloerPairOfPants.productClass_vadd
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) (B : Puncture → SphericalPeriodGroup a c) :
    hu.productClass (fun q ↦ B q +ᵥ κ q) = hu.productClass κ - B .zero - B .one + B .inf :=
  pairOfPantsClass_vadd ..

end TauCeti.SmoothTwoForm
