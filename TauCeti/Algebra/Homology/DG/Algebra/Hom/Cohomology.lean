/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Cohomology
public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Basic

/-!
# Functoriality of the cohomology algebra

A morphism of differential graded algebras induces a graded algebra homomorphism on cohomology,
compatibly with identities and composition. Cohomology, viewed with zero differential, is itself
a DG algebra; the bundled cohomology morphisms provide the maps used in strict span formality.

The induced map is obtained in two stages.  Commutation with the differentials first restricts the
underlying algebra homomorphism to cycles and sends boundaries to boundaries.  The quotient
universal property then descends this map to cohomology.  Its preservation of the cohomological
grading follows from the description of a homogeneous cohomology class by a homogeneous cycle
representative.

Functoriality is what makes cohomology a usable invariant: it is the source of the notion of a
quasi-isomorphism, a morphism inducing an isomorphism on cohomology, and it is the shadow on
cohomology of the comparison between differential graded algebras and `A∞` algebras.

## Main definitions

* `TauCeti.DGAlgHom.cyclesMap`: the induced graded algebra homomorphism on cycles.
* `TauCeti.DGAlgHom.cohomologyMap`: the induced graded algebra homomorphism on cohomology.
* `TauCeti.DGAlgHom.cohomologyDGAlgHom`: the cohomology map bundled as a morphism of
  zero-differential DG algebras.
* `TauCeti.dgAlgHomCohomologyOfZero`: the DG morphism from a zero-differential algebra to its
  cohomology.

## Main results

* `TauCeti.DGAlgHom.bijective_cohomologyMap_of_bijective`: a bijective DG morphism induces a
  bijective cohomology map.
* `TauCeti.bijective_cohomologyMap_dgAlgHomCohomologyOfZero`: the canonical morphism from a
  zero-differential algebra to its cohomology induces a bijective cohomology map.
* `TauCeti.DGAlgHom.bijective_cohomologyMap_of_apply_eq_mk`: a DG morphism from `A` to its
  cohomology with zero differential sending each cycle to its class is a quasi-isomorphism.

* `TauCeti.DGAlgHom.cohomologyMap_mk`: the cohomology map sends the class of a cycle to the class
  of its image.
* `TauCeti.DGAlgHom.cohomologyMap_id` and `TauCeti.DGAlgHom.cohomologyMap_comp`: passage to
  cohomology preserves identities and composition.
* `TauCeti.DGAlgHom.bijective_cohomologyMap_comp_iff` and
  `TauCeti.DGAlgHom.bijective_cohomologyMap_comp_iff'`: the two-out-of-three property of
  quasi-isomorphisms when one factor is a quasi-isomorphism.
* `TauCeti.DGAlgHom.bijective_cohomologyMap_iff_forall_cycles`: the quasi-isomorphism condition
  expressed directly on cycles and boundaries.
* `TauCeti.DGAlgHom.exists_d_eq_and_apply_eq` and `TauCeti.DGAlgHom.exists_mem_d_eq_and_apply_eq`:
  along a surjective quasi-isomorphism `f`, a cycle `z` whose image is the boundary of `c` is the
  boundary of a preimage of `c`; this is the obstruction step of the lifting lemma for Sullivan
  algebras.
* `TauCeti.DGAlgHom.cohomologyMap_eq_iff` and `TauCeti.DGAlgHom.cohomologyMap_eq_of_homotopy`: two
  morphisms agree on cohomology when they differ by boundaries on cycles, in particular when they
  are chain homotopic.

## References

* B. Keller, *Deriving DG categories*, Section 1.
* B. Keller, *Introduction to A-infinity algebras and modules*, Section 3.1.
-/

public section

namespace TauCeti

universe uR uA uB uC

variable {R : Type uR} {A : Type uA} {B : Type uB} {C : Type uC}
  [CommRing R] [Ring A] [Ring B] [Ring C]
  [Algebra R A] [Algebra R B] [Algebra R C]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} {𝒞 : ℤ → Submodule R C}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C}

namespace DGAlgHom

variable {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
  {hC : IsDGAlgebra 𝒞 dC}

/-- A DG algebra morphism restricts to a graded algebra homomorphism on cycles. -/
def cyclesMap (f : DGAlgHom hA hB) : hA.cyclesDeg →ₐᵍ[R] hB.cyclesDeg where
  __ := (f.toGradedAlgHom.toAlgHom.comp hA.cycles.val).codRestrict hB.cycles fun z => by
    rw [hB.mem_cycles]
    calc
      dB ((f.toGradedAlgHom.toAlgHom.comp hA.cycles.val) z) =
          f (dA (z : A)) := f.map_d (z : A)
      _ = 0 := by rw [hA.mem_cycles.mp z.property, map_zero]
  map_mem hz :=
    hB.mem_cyclesDeg.mpr (f.toGradedAlgHom.map_mem (hA.mem_cyclesDeg.mp hz))

@[simp]
theorem cyclesMap_apply_coe (f : DGAlgHom hA hB) (z : hA.cycles) :
    ((f.cyclesMap z : hB.cycles) : B) = f (z : A) := (rfl)

/-- Restriction to cycles preserves identity morphisms. -/
@[simp]
theorem cyclesMap_id (hA : IsDGAlgebra 𝒜 dA) :
    (DGAlgHom.id hA).cyclesMap = GradedAlgHom.id R hA.cyclesDeg := by
  apply GradedAlgHom.ext
  intro z
  apply Subtype.ext
  simp only [cyclesMap_apply_coe, id_apply, GradedAlgHom.id_apply]

/-- Restriction to cycles preserves composition. -/
@[simp]
theorem cyclesMap_comp (g : DGAlgHom hB hC) (f : DGAlgHom hA hB) :
    (g.comp f).cyclesMap = g.cyclesMap.comp f.cyclesMap := by
  apply GradedAlgHom.ext
  intro z
  apply Subtype.ext
  simp only [cyclesMap_apply_coe, comp_apply, GradedAlgHom.comp_apply]

/-- The restriction of a DG algebra morphism to cycles sends boundaries to boundaries. -/
theorem cyclesMap_mem_boundaries (f : DGAlgHom hA hB) {z : hA.cycles}
    (hz : z ∈ hA.boundaries) : f.cyclesMap z ∈ hB.boundaries := by
  rw [hA.mem_boundaries] at hz
  obtain ⟨a, ha⟩ := hz
  have himage : f.cyclesMap z =
      (⟨dB (f a), hB.map_mem_cycles (f a)⟩ : hB.cycles) := by
    apply Subtype.ext
    calc
      (f.cyclesMap z : B) = f (z : A) := cyclesMap_apply_coe f z
      _ = f (dA a) := congrArg f ha.symm
      _ = dB (f a) := (f.map_d a).symm
  rw [himage]
  exact hB.map_mem_boundaries (f a)

/-- The boundary ideal of the source lands in the boundary ideal of the target: the hypothesis
under which the map on cycles descends to the quotients. -/
theorem boundaries_le_comap_boundaries (f : DGAlgHom hA hB) :
    hA.boundaries.asIdeal ≤ hB.boundaries.asIdeal.comap f.cyclesMap.toAlgHom := fun _z hz =>
  TwoSidedIdeal.mem_asIdeal.mpr (f.cyclesMap_mem_boundaries (TwoSidedIdeal.mem_asIdeal.mp hz))

/-- A DG algebra morphism induces a graded algebra homomorphism on cohomology. -/
noncomputable def cohomologyMap (f : DGAlgHom hA hB) :
    hA.cohomologyGrading →ₐᵍ[R] hB.cohomologyGrading where
  __ := Ideal.quotientMapₐ hB.boundaries.asIdeal f.cyclesMap.toAlgHom
    f.boundaries_le_comap_boundaries
  map_mem := fun {p} {x} hx => by
    obtain ⟨z, hz, rfl⟩ := hA.mem_cohomologyGrading.mp hx
    exact hB.mem_cohomologyGrading.mpr
      ⟨f.cyclesMap z, f.toGradedAlgHom.map_mem hz, (Ideal.quotient_map_mkₐ ..).symm⟩

/-- The cohomology map sends the class of a cycle to the class of its image. -/
@[simp]
theorem cohomologyMap_mk (f : DGAlgHom hA hB) (z : hA.cycles) :
    f.cohomologyMap (Ideal.Quotient.mk hA.boundaries.asIdeal z) =
      Ideal.Quotient.mk hB.boundaries.asIdeal (f.cyclesMap z) :=
  Ideal.quotient_map_mkₐ ..

/-- The underlying additive map of `f.cohomologyMap` agrees with the general additive-chain-map
descent `IsDGAlgebra.cohomologyMap`. -/
theorem cohomologyMap_toAddMonoidHom (f : DGAlgHom hA hB) :
    f.cohomologyMap.toAlgHom.toRingHom.toAddMonoidHom =
      hA.cohomologyMap hB f.toAlgHom.toRingHom.toAddMonoidHom f.map_d :=
  Ideal.Quotient.addMonoidHom_ext fun z ↦ by
    simp only [AlgHom.toRingHom_eq_coe, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
      RingHom.coe_coe, GradedAlgHom.coe_toAlgHom, cohomologyMap_mk, IsDGAlgebra.cohomologyMap_mk]
    refine congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)
    simp [cyclesMap_apply_coe]

/-- Passage to cohomology sends the identity DG algebra morphism to the identity graded algebra
homomorphism. -/
@[simp]
theorem cohomologyMap_id (hA : IsDGAlgebra 𝒜 dA) :
    (DGAlgHom.id hA).cohomologyMap = GradedAlgHom.id R hA.cohomologyGrading := by
  apply GradedAlgHom.ext
  intro x
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [cohomologyMap_mk, cyclesMap_id, GradedAlgHom.id_apply]

/-- Passage to cohomology preserves composition of DG algebra morphisms. -/
@[simp]
theorem cohomologyMap_comp (g : DGAlgHom hB hC) (f : DGAlgHom hA hB) :
    (g.comp f).cohomologyMap = g.cohomologyMap.comp f.cohomologyMap := by
  apply GradedAlgHom.ext
  intro x
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [cohomologyMap_mk, GradedAlgHom.comp_apply, cyclesMap_comp]

/-- **Two out of three** for quasi-isomorphisms: when `f` is a quasi-isomorphism, `g ∘ f` is one if
and only if `g` is. -/
theorem bijective_cohomologyMap_comp_iff (g : DGAlgHom hB hC) {f : DGAlgHom hA hB}
    (hf : Function.Bijective f.cohomologyMap) :
    Function.Bijective (g.comp f).cohomologyMap ↔ Function.Bijective g.cohomologyMap := by
  rw [cohomologyMap_comp]
  exact Function.Bijective.of_comp_iff _ hf

/-- **Two out of three** for quasi-isomorphisms: when `g` is a quasi-isomorphism, `g ∘ f` is one if
and only if `f` is. -/
theorem bijective_cohomologyMap_comp_iff' {g : DGAlgHom hB hC}
    (hg : Function.Bijective g.cohomologyMap) (f : DGAlgHom hA hB) :
    Function.Bijective (g.comp f).cohomologyMap ↔ Function.Bijective f.cohomologyMap := by
  rw [cohomologyMap_comp]
  exact Function.Bijective.of_comp_iff' hg _

/-- A DG morphism induces a DG morphism between the cohomology algebras equipped with
zero differentials. -/
noncomputable def cohomologyDGAlgHom (f : DGAlgHom hA hB) :
    DGAlgHom (isDGAlgebra_zero hA.cohomologyGrading)
      (isDGAlgebra_zero hB.cohomologyGrading) where
  toGradedAlgHom := f.cohomologyMap
  map_d' _ := (map_zero f.cohomologyMap).symm

/-- The underlying graded algebra map is the cohomology map. -/
@[simp]
theorem cohomologyDGAlgHom_toGradedAlgHom (f : DGAlgHom hA hB) :
    f.cohomologyDGAlgHom.toGradedAlgHom = f.cohomologyMap := by
  simp only [cohomologyDGAlgHom]

/-- The induced DG morphism evaluates by the cohomology map. -/
@[simp]
theorem cohomologyDGAlgHom_apply (f : DGAlgHom hA hB) (a : hA.Cohomology) :
    f.cohomologyDGAlgHom a = f.cohomologyMap a := by
  simp [cohomologyDGAlgHom]

/-- The underlying function of the induced DG morphism is the cohomology map. -/
@[simp]
theorem coe_cohomologyDGAlgHom (f : DGAlgHom hA hB) :
    ⇑f.cohomologyDGAlgHom = ⇑f.cohomologyMap := funext (cohomologyDGAlgHom_apply f)

/-- The cohomology DG morphism preserves identities. -/
@[simp]
theorem cohomologyDGAlgHom_id (hA : IsDGAlgebra 𝒜 dA) :
    (DGAlgHom.id hA).cohomologyDGAlgHom = DGAlgHom.id
      (isDGAlgebra_zero hA.cohomologyGrading) := by
  apply DGAlgHom.ext
  intro a
  simp only [cohomologyDGAlgHom_apply, cohomologyMap_id,
    GradedAlgHom.id_apply, DGAlgHom.id_apply]

/-- The cohomology DG morphism preserves composition. -/
@[simp]
theorem cohomologyDGAlgHom_comp (g : DGAlgHom hB hC) (f : DGAlgHom hA hB) :
    (g.comp f).cohomologyDGAlgHom = g.cohomologyDGAlgHom.comp f.cohomologyDGAlgHom := by
  apply DGAlgHom.ext
  intro a
  simp only [cohomologyDGAlgHom_apply, cohomologyMap_comp,
    GradedAlgHom.comp_apply, DGAlgHom.comp_apply]

/-- A DG algebra morphism induces a bijection on cohomology algebras if and only if every target
cycle agrees modulo target boundaries with the image of a source cycle, and every source cycle
mapped to a target boundary is already a source boundary. -/
theorem bijective_cohomologyMap_iff_forall_cycles (f : DGAlgHom hA hB) :
    Function.Bijective f.cohomologyMap ↔
      (∀ y ∈ hB.cycles, ∃ x ∈ hA.cycles, f x - y ∈ LinearMap.range dB) ∧
        (∀ x ∈ hA.cycles, f x ∈ LinearMap.range dB → x ∈ LinearMap.range dA) := by
  rw [Function.Bijective, injective_iff_map_eq_zero, Function.Surjective,
    Ideal.Quotient.mk_surjective.forall, Ideal.Quotient.mk_surjective.forall, and_comm]
  simp only [Ideal.Quotient.mk_surjective.exists, f.cohomologyMap_mk,
    ← sub_eq_zero (b := Ideal.Quotient.mk _ _), ← map_sub, hA.quotientMk_eq_zero_iff,
    hB.quotientMk_eq_zero_iff, hA.mem_boundaries, hB.mem_boundaries, Subalgebra.coe_sub,
    f.cyclesMap_apply_coe, Subtype.forall, Subtype.exists, exists_prop]

/-- A bijective DG algebra morphism induces a bijection on cohomology. -/
theorem bijective_cohomologyMap_of_bijective (f : DGAlgHom hA hB)
    (hf : Function.Bijective f) : Function.Bijective f.cohomologyMap := by
  refine f.bijective_cohomologyMap_iff_forall_cycles.2 ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := hf.2 y
    refine ⟨x, hA.mem_cycles.2 (hf.1 ?_), ?_⟩
    · rw [← f.map_d, map_zero]
      exact hB.mem_cycles.1 hy
    · rw [sub_self]
      exact Submodule.zero_mem _
  · intro x _ hx
    obtain ⟨b, hb⟩ := hx
    obtain ⟨a, rfl⟩ := hf.2 b
    refine ⟨a, hf.1 ?_⟩
    rw [← f.map_d]
    exact hb

/-- **Lifting a cell along a surjective quasi-isomorphism.** Let `f : A → B` be a surjective
morphism of differential graded algebras inducing a bijection on cohomology. If `z` is a cycle of
`A` and `c ∈ B` satisfies `dB c = f z`, then `z = dA a` for some `a` with `f a = c`. For `c = 0`
this says that the kernel of `f` is acyclic. -/
theorem exists_d_eq_and_apply_eq (f : DGAlgHom hA hB) (hf : Function.Surjective f)
    (hfc : Function.Bijective f.cohomologyMap) {z : A} (hz : dA z = 0) {c : B}
    (hc : dB c = f z) : ∃ a, dA a = z ∧ f a = c := by
  obtain ⟨hsurj, hinj⟩ := f.bijective_cohomologyMap_iff_forall_cycles.1 hfc
  obtain ⟨a₀, rfl⟩ := hf c
  -- `z - dA a₀` is a cycle mapped to `0`, hence a boundary `dA a₁`.
  obtain ⟨a₁, ha₁⟩ := hinj (z - dA a₀)
    (by rw [hA.mem_cycles, map_sub, hz, hA.sq_zero, sub_zero])
    ⟨0, by rw [map_zero, map_sub, ← f.map_d, hc, sub_self]⟩
  -- `f a₁` is a cycle, so it is the image of a cycle `w` up to a boundary `dB (f a₂)`.
  obtain ⟨w, hw, b, hb⟩ := hsurj (f a₁)
    (by rw [hB.mem_cycles, f.map_d, ha₁, map_sub, ← f.map_d, hc, sub_self])
  obtain ⟨a₂, rfl⟩ := hf b
  refine ⟨a₀ + a₁ - w + dA a₂, ?_, ?_⟩
  · rw [map_add, map_sub, map_add, ha₁, hA.mem_cycles.1 hw, hA.sq_zero]
    abel
  · rw [map_add, map_sub, map_add, ← f.map_d, hb]
    abel

/-- **Lifting a homogeneous cell along a surjective quasi-isomorphism.** Let `f : A → B` be a
surjective morphism of differential graded algebras inducing a bijection on cohomology. If `z` is
a cycle of `A` of degree `p + 1` and `c ∈ B` of degree `p` satisfies `dB c = f z`, then
`z = dA a` for some `a` of degree `p` with `f a = c`. -/
theorem exists_mem_d_eq_and_apply_eq (f : DGAlgHom hA hB) (hf : Function.Surjective f)
    (hfc : Function.Bijective f.cohomologyMap) {p : ℤ} {z : A} (hzp : z ∈ 𝒜 (p + 1))
    (hz : dA z = 0) {c : B} (hcp : c ∈ ℬ p) (hc : dB c = f z) :
    ∃ a ∈ 𝒜 p, dA a = z ∧ f a = c := by
  obtain ⟨a, rfl, rfl⟩ := f.exists_d_eq_and_apply_eq hf hfc hz hc
  refine ⟨DirectSum.decompose 𝒜 a p, SetLike.coe_mem _, ?_, ?_⟩
  · rw [hA.toIsNonUnitalDGAlgebra.map_decompose, DirectSum.decompose_of_mem_same _ hzp]
  · rw [map_directSumDecompose 𝒜 ℬ, DirectSum.decompose_of_mem_same _ hcp]

/-- Two DG algebra morphisms induce the same graded algebra homomorphism on cohomology exactly when
their underlying additive chain maps induce the same additive map. -/
private theorem cohomologyMap_eq_iff_toAddMonoidHom (f g : DGAlgHom hA hB) :
    f.cohomologyMap = g.cohomologyMap ↔
      hA.cohomologyMap hB f.toAlgHom.toRingHom.toAddMonoidHom f.map_d =
        hA.cohomologyMap hB g.toAlgHom.toRingHom.toAddMonoidHom g.map_d := by
  rw [← cohomologyMap_toAddMonoidHom, ← cohomologyMap_toAddMonoidHom]
  exact ⟨fun h ↦ by rw [h], fun h ↦ GradedAlgHom.ext fun x ↦ by simpa using DFunLike.congr_fun h x⟩

/-- Two DG algebra morphisms induce the same map on cohomology exactly when their difference sends
every cycle to a boundary. -/
theorem cohomologyMap_eq_iff (f g : DGAlgHom hA hB) :
    f.cohomologyMap = g.cohomologyMap ↔ ∀ z ∈ hA.cycles, f z - g z ∈ LinearMap.range dB := by
  rw [cohomologyMap_eq_iff_toAddMonoidHom, IsDGAlgebra.cohomologyMap_eq_iff]
  simp

/-- **Homotopy invariance.** Chain homotopic DG algebra morphisms induce the same map on
cohomology: if `f - g = d s + s d` for a linear map `s : A → B`, then `f` and `g` agree on
cohomology. -/
theorem cohomologyMap_eq_of_homotopy (f g : DGAlgHom hA hB) (s : A →ₗ[R] B)
    (hs : ∀ a, f a - g a = dB (s a) + s (dA a)) : f.cohomologyMap = g.cohomologyMap :=
  (cohomologyMap_eq_iff_toAddMonoidHom f g).mpr
    (hA.cohomologyMap_eq_of_homotopy hB _ _ s.toAddMonoidHom fun a ↦ by simpa using hs a)

end DGAlgHom

section ZeroDifferential

variable (𝒜)

/-- The canonical identification of a zero-differential algebra with its cohomology,
as a morphism of differential graded algebras with zero differential. -/
noncomputable def dgAlgHomCohomologyOfZero : DGAlgHom (isDGAlgebra_zero 𝒜)
    (isDGAlgebra_zero (isDGAlgebra_zero 𝒜).cohomologyGrading) where
  toAlgHom := (algEquivCohomologyOfZero 𝒜).toAlgHom
  map_mem := by
    intro p a ha
    rw [← map_algEquivCohomologyOfZero_eq_cohomologyGrading 𝒜 p]
    exact Submodule.mem_map.2 ⟨a, ha, rfl⟩
  map_d' _ := (map_zero (algEquivCohomologyOfZero 𝒜).toAlgHom).symm

/-- The canonical DG morphism evaluates by the canonical algebra equivalence. -/
@[simp]
theorem dgAlgHomCohomologyOfZero_apply (a : A) :
    dgAlgHomCohomologyOfZero 𝒜 a = algEquivCohomologyOfZero 𝒜 a := by
  simp [dgAlgHomCohomologyOfZero]

/-- The underlying function of the canonical DG morphism is the algebra equivalence. -/
theorem coe_dgAlgHomCohomologyOfZero :
    ⇑(dgAlgHomCohomologyOfZero 𝒜) = ⇑(algEquivCohomologyOfZero 𝒜) :=
  funext (dgAlgHomCohomologyOfZero_apply 𝒜)

end ZeroDifferential

/-- The canonical zero-differential DG morphism induces a bijection on cohomology. -/
theorem bijective_cohomologyMap_dgAlgHomCohomologyOfZero :
    Function.Bijective (dgAlgHomCohomologyOfZero 𝒜).cohomologyMap := by
  apply (dgAlgHomCohomologyOfZero 𝒜).bijective_cohomologyMap_of_bijective
  rw [coe_dgAlgHomCohomologyOfZero]
  exact (algEquivCohomologyOfZero 𝒜).bijective

variable {hA : IsDGAlgebra 𝒜 dA} in
/-- A DG morphism from `A` to its cohomology algebra with zero differential which sends every
cycle to its own cohomology class induces a bijection on cohomology. -/
theorem DGAlgHom.bijective_cohomologyMap_of_apply_eq_mk
    (ψ : DGAlgHom hA (isDGAlgebra_zero hA.cohomologyGrading))
    (hψ : ∀ z (hz : z ∈ hA.cycles), ψ z = Ideal.Quotient.mk hA.boundaries.asIdeal ⟨z, hz⟩) :
    Function.Bijective ψ.cohomologyMap := by
  refine ψ.bijective_cohomologyMap_iff_forall_cycles.2 ⟨fun y _ ↦ ?_, fun z hz hψz ↦ ?_⟩
  · obtain ⟨⟨z, hz⟩, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨z, hz, by rw [hψ z hz, sub_self]; exact zero_mem _⟩
  · rwa [LinearMap.range_zero, Submodule.mem_bot, hψ z hz, hA.quotientMk_eq_zero_iff,
      hA.mem_boundaries] at hψz

end TauCeti
