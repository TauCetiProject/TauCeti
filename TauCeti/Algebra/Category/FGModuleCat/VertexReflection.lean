/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import TauCeti.CategoryTheory.Inserter.VertexReflection
import TauCeti.Algebra.Category.FGModuleCat.DivisionRing
import TauCeti.Algebra.Category.FGModuleCat.Finrank
import TauCeti.Algebra.Category.FGModuleCat.Zero
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Vertex reflection over division rings

Consider representations of a family of additive functors `T i j` between the categories of
finite-dimensional vector spaces over division rings `D i`. Over a division ring the total map
into a sink `k` fails to be surjective exactly when the one-dimensional representation
concentrated at `k` splits off, and dually for the total map out of a source. So the reflection
functors at `k` are inverse equivalences between the representations without this summand.

By rank-nullity, for such representations the old and the new dimension at `k` add up to the
dimension of the sum of all spaces that map to `k`. The other dimensions do not change.

## Main definitions

* `CategoryTheory.Inserter.FamilyRep.vertexSimple`: the one-dimensional representation at a vertex.
* `CategoryTheory.Inserter.FamilyRep.withoutVertexSimple`: the representations of which the vertex
  simple is not a direct summand.
* `CategoryTheory.Inserter.FamilyRep.VertexDuality.withoutVertexSimpleEquivalence`: the
  reflection functors as inverse equivalences between these representations.

## Main results

* `CategoryTheory.Inserter.FamilyRep.VertexDuality.finrank_sinkReflection_obj_self` and
  `CategoryTheory.Inserter.FamilyRep.VertexDuality.finrank_sourceReflection_obj_self`: the
  dimension at the reflected vertex.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite representation type*,
LNM 832 (1980), §1, pp. 233–234 and §3, p. 236.
-/

public section

open CategoryTheory Limits

universe u v

attribute [local instance] Abelian.hasFiniteBiproducts

namespace CategoryTheory.Inserter.FamilyRep

variable {ι : Type v} {D : ι → Type u} [∀ i, DivisionRing (D i)]
  {T T' : ∀ i j, FGModuleCat.{u} (D i) ⥤ FGModuleCat.{u} (D j)}

section Simple

variable [DecidableEq ι]

/-- The representation with the one-dimensional space `D k` at the vertex `k` and zero elsewhere. -/
noncomputable abbrev vertexSimple (T : ∀ i j, FGModuleCat.{u} (D i) ⥤ FGModuleCat.{u} (D j))
    (k : ι) : FamilyRep T :=
  single T k (FGModuleCat.of (D k) (D k))

/-- The representations `X` such that the vertex simple at `k` is not a retract of `X`, that is, not
a direct summand. -/
def withoutVertexSimple (T : ∀ i j, FGModuleCat.{u} (D i) ⥤ FGModuleCat.{u} (D j)) (k : ι) :
    ObjectProperty (FamilyRep T) :=
  fun X ↦ ¬ Nonempty (Retract (vertexSimple T k) X)

/-- Membership in `withoutVertexSimple` means that the vertex simple is not a retract. -/
theorem withoutVertexSimple_iff {k : ι} (X : FamilyRep T) :
    withoutVertexSimple T k X ↔ ¬ Nonempty (Retract (vertexSimple T k) X) := Iff.rfl

/-- The vertex simple at `k` has dimension one at `k` and zero elsewhere. -/
theorem finrank_vertexSimple_obj (k i : ι) :
    Module.finrank (D i) ((vertexSimple T k).obj i) = if i = k then 1 else 0 := by
  split_ifs with h
  · subst i
    rw [single_obj_self]
    exact Module.finrank_self _
  · have := FGModuleCat.isZero_iff_subsingleton.mp (isZero_single_obj T k (.of (D k) (D k)) h)
    exact Module.finrank_zero_of_subsingleton

section
variable {k : ι}

private theorem not_isZero_vertexSimple_obj : ¬ IsZero ((vertexSimple T k).obj k) := by
  rw [single_obj_self]
  exact FGModuleCat.isZero_iff_subsingleton.not.mpr (not_subsingleton (D k))

private theorem exists_factor {Y Z : FGModuleCat.{u} (D k)} (g : Y ⟶ Z) (hg : g ≠ 0) :
    ∃ (i : (vertexSimple T k).obj k ⟶ Y) (p : Z ⟶ (vertexSimple T k).obj k),
      i ≫ g ≫ p = 𝟙 ((vertexSimple T k).obj k) := by
  rw [single_obj_self]
  exact FGModuleCat.exists_comp_eq_id_of_ne_zero g hg

variable [Finite ι]

/-- The total map into a sink is an epimorphism exactly when the vertex simple does not split
off. -/
theorem epi_sinkComma_iff [∀ i j, (T i j).Additive] (hT : ∀ j X, IsZero ((T k j).obj X))
    (X : FamilyRep T) :
    Epi ((sinkComma T k).obj X).hom ↔ withoutVertexSimple T k X :=
  epi_sinkComma_iff_not_retract (fun _ hi ↦ isZero_single_obj T k _ hi)
    not_isZero_vertexSimple_obj exists_factor hT X

namespace VertexDuality

variable (E : VertexDuality T T' k) [∀ i j, (T i j).Additive]

/-- The total map out of a source is a monomorphism exactly when the vertex simple does not split
off. -/
theorem mono_sourceComma_iff (X : FamilyRep T') :
    Mono (E.sourceComma.obj X).hom ↔ withoutVertexSimple T' k X :=
  E.mono_sourceComma_iff_not_retract (fun _ hi ↦ isZero_single_obj T' k _ hi)
    not_isZero_vertexSimple_obj exists_factor X

/-- Reflection at the sink `k` of `T` and reflection at the source `k` of `T'` are inverse
equivalences between the representations without the vertex simple at `k` as a direct summand. -/
noncomputable def withoutVertexSimpleEquivalence :
    (withoutVertexSimple T k).FullSubcategory ≌ (withoutVertexSimple T' k).FullSubcategory :=
  (ObjectProperty.fullSubcategoryCongr
    (funext fun X ↦ propext (epi_sinkComma_iff E.isZero_sink X).symm)).trans
  (E.reflectionEquivalence.trans
    (ObjectProperty.fullSubcategoryCongr (funext fun X ↦ propext (E.mono_sourceComma_iff X))))

/-- On underlying representations, the equivalence is the reflection functor at the sink. -/
theorem withoutVertexSimpleEquivalence_functor_comp_ι :
    E.withoutVertexSimpleEquivalence.functor ⋙ ObjectProperty.ι _ =
      ObjectProperty.ι _ ⋙ E.sinkReflection :=
  congrArg ((ObjectProperty.fullSubcategoryCongr
    (funext fun X ↦ propext (epi_sinkComma_iff E.isZero_sink X).symm)).functor ⋙ ·)
    E.reflectionEquivalence_functor_comp_ι

/-- On underlying representations, the inverse is the reflection functor at the source. -/
theorem withoutVertexSimpleEquivalence_inverse_comp_ι :
    E.withoutVertexSimpleEquivalence.inverse ⋙ ObjectProperty.ι _ =
      ObjectProperty.ι _ ⋙ E.sourceReflection :=
  congrArg ((ObjectProperty.fullSubcategoryCongr
    (funext fun X ↦ propext (E.mono_sourceComma_iff X))).inverse ⋙ ·)
    E.reflectionEquivalence_inverse_comp_ι

end VertexDuality

end

end Simple

namespace VertexDuality

variable {k : ι} (E : VertexDuality T T' k)

section

variable [Finite ι]

/-- Reflection at a sink does not change the dimensions at the other vertices. -/
theorem finrank_sinkReflection_obj_of_ne (X : FamilyRep T) {i : ι} (hi : i ≠ k) :
    Module.finrank (D i) ((E.sinkReflection.obj X).obj i) = Module.finrank (D i) (X.obj i) :=
  (FGModuleCat.isoToLinearEquiv ((E.sinkReflectionEval hi).app X)).finrank_eq

/-- Reflection at a source does not change the dimensions at the other vertices. -/
theorem finrank_sourceReflection_obj_of_ne (X : FamilyRep T') {i : ι} (hi : i ≠ k) :
    Module.finrank (D i) ((E.sourceReflection.obj X).obj i) = Module.finrank (D i) (X.obj i) :=
  (FGModuleCat.isoToLinearEquiv ((E.sourceReflectionEval hi).app X)).finrank_eq

end

variable [Fintype ι]

private theorem finrank_incoming_obj (E : VertexDuality T T' k)
    (V : ∀ i, FGModuleCat.{u} (D i)) (X : FamilyRep (away T k))
    (hV : ∀ i : {i // i ≠ k}, X.obj i = V i) :
    Module.finrank (D k) ((incoming T k).obj X) =
      ∑ i, Module.finrank (D k) ((T i k).obj (V i)) := by
  classical
  have h0 := FGModuleCat.isZero_iff_subsingleton.mp (E.isZero_sink k (V k))
  rw [Fintype.sum_eq_add_sum_subtype_ne _ k,
    Module.finrank_zero_of_subsingleton (M := (T k k).obj (V k)), zero_add,
    incoming_obj, FGModuleCat.finrank_biproduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hV i]

variable [DecidableEq ι]

/-- If the vertex simple is not a direct summand of `X`, then the dimensions at the sink before and
after reflection add up to the dimension of the sum of the spaces that map to the sink. -/
theorem finrank_sinkReflection_obj_self [∀ i j, (T i j).Additive] {X : FamilyRep T}
    (hX : withoutVertexSimple T k X) :
    Module.finrank (D k) ((E.sinkReflection.obj X).obj k) + Module.finrank (D k) (X.obj k) =
      ∑ i, Module.finrank (D k) ((T i k).obj (X.obj i)) := by
  have := (epi_sinkComma_iff E.isZero_sink X).mpr hX
  have he := (TauCeti.AbelianK0.AdditiveInvariant.finrank (D k)).map_shortExact
    (TauCeti.kernelSequence_shortExact ((sinkComma T k).obj X).hom)
  simp only [TauCeti.AbelianK0.AdditiveInvariant.finrank_obj] at he
  rw [(FGModuleCat.isoToLinearEquiv (E.sinkReflectionObjIsoKernel X)).finrank_eq,
    ← E.finrank_incoming_obj X.obj ((sinkComma T k).obj X).left fun _ ↦ rfl]
  exact_mod_cast he.symm

/-- If the vertex simple is not a direct summand of `Y`, then the dimensions at the source before
and after reflection add up to the dimension of the sum of the spaces that map to the reflected
vertex. -/
theorem finrank_sourceReflection_obj_self [∀ i j, (T i j).Additive] {Y : FamilyRep T'}
    (hY : withoutVertexSimple T' k Y) :
    Module.finrank (D k) ((E.sourceReflection.obj Y).obj k) + Module.finrank (D k) (Y.obj k) =
      ∑ i, Module.finrank (D k) ((T i k).obj (Y.obj i)) := by
  have := (E.mono_sourceComma_iff Y).mpr hY
  have he := (TauCeti.AbelianK0.AdditiveInvariant.finrank (D k)).map_shortExact
    (TauCeti.cokernelSequence_shortExact (E.sourceComma.obj Y).hom)
  simp only [TauCeti.AbelianK0.AdditiveInvariant.finrank_obj] at he
  rw [(FGModuleCat.isoToLinearEquiv (E.sourceReflectionObjIsoCokernel Y)).finrank_eq, add_comm,
    ← E.finrank_incoming_obj Y.obj (E.sourceComma.obj Y).right fun _ ↦ rfl]
  exact_mod_cast he.symm

end VertexDuality

end CategoryTheory.Inserter.FamilyRep
