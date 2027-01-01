/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Inserter.Basic
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.Logic.Equiv.Prod
public import TauCeti.CategoryTheory.Comma.Reflection.Vertex
import TauCeti.CategoryTheory.Inserter.Preadditive
import TauCeti.CategoryTheory.Preadditive.Pi
import TauCeti.CategoryTheory.Retract.Basic

/-!
# Reflection at a vertex of a family of functors

Let `T i j : C i ⥤ C j` be functors between finitely many categories, one for each ordered
pair of vertices. A representation of `T` consists of objects `X i` of `C i` and morphisms
`(T i j).obj (X i) ⟶ X j`. Quiver representations and representations of species have this form.

A vertex `k` is a sink if the functors `T k j` out of it vanish. A representation is then the
same as its restriction to the vertices other than `k`, together with one morphism
`⨁ i ≠ k, T i k (X i) ⟶ X k`. Replacing this morphism by its kernel gives a representation in
which `k` has become a source: if `T' k i` is left adjoint to `T i k`, the components of the
kernel inclusion are the same as morphisms `T' k i (ker) ⟶ X i`. Cokernels give the reflection
back. Since only adjunctions are used, the construction does not depend on how `T` and `T'`
arise, and it covers both reflection at a sink and reflection at a source.

## Main definitions

* `CategoryTheory.Inserter.FamilyRep`: representations of a family of functors.
* `CategoryTheory.Inserter.FamilyRep.single`: the representation concentrated at one vertex.
* `CategoryTheory.Inserter.FamilyRep.VertexDuality`: the data relating a family with a sink `k`
  to a family with a source `k`.
* `CategoryTheory.Inserter.FamilyRep.VertexDuality.sinkReflection` and
  `CategoryTheory.Inserter.FamilyRep.VertexDuality.sourceReflection`: the reflection functors.
* `CategoryTheory.Inserter.FamilyRep.VertexDuality.reflectionAdjunction`: reflection at the source
  is left adjoint to reflection at the sink.
* `CategoryTheory.Inserter.FamilyRep.VertexDuality.reflectionEquivalence`: the reflection functors
  are inverse equivalences between the representations whose total map into `k` is an epimorphism
  and those whose total map out of `k` is a monomorphism.

## Main results

* `CategoryTheory.Inserter.FamilyRep.epi_sinkComma_iff_not_retract` and
  `CategoryTheory.Inserter.FamilyRep.VertexDuality.mono_sourceComma_iff_not_retract`: if the
  identity of `S k` factors through every nonzero morphism of `C k`, then these two conditions say
  that a representation `S` concentrated at `k` is not a retract.

## References

* P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite representation
  type*, LNM 832 (1980), §1, pp. 233–234 and §3, p. 236.
* S. Oppermann, *Auslander–Reiten theory of representation-directed Artinian rings*,
  Construction 5.6.
-/

public section

open CategoryTheory Limits

universe w v u

namespace CategoryTheory.Inserter

/-- A dependent function may be prescribed separately at `k` and at the other indices. -/
private theorem exists_pi_extend {ι : Type*} (k : ι) {α : ι → Type*} (a : α k)
    (b : ∀ i : {i // i ≠ k}, α i) : ∃ f : ∀ i, α i, f k = a ∧ ∀ i : {i // i ≠ k}, f i = b i := by
  classical
  obtain ⟨f, hf⟩ := (Equiv.piSplitAt k α).surjective (a, b)
  exact ⟨f, congrArg (·.1) hf, congrFun (congrArg (·.2) hf)⟩

variable {ι : Type w} {C : ι → Type u} [∀ i, Category.{v} (C i)]

/-- Representations of a family of functors `T i j : C i ⥤ C j`: objects `X.obj i` of `C i` with
morphisms `X.hom (i, j) : (T i j).obj (X.obj i) ⟶ X.obj j`. -/
abbrev FamilyRep (T : ∀ i j, C i ⥤ C j) :=
  Inserter (Functor.pi' fun p : ι × ι ↦ Pi.eval C p.1 ⋙ T p.1 p.2)
    (Pi.comap C (_root_.Prod.snd : ι × ι → ι))

namespace FamilyRep

variable {T T' : ∀ i j, C i ⥤ C j}

/-- The commuting square of a morphism at one ordered pair of vertices. -/
@[reassoc]
theorem comm_apply {X Y : FamilyRep T} (f : X ⟶ Y) (i j : ι) :
    (T i j).map (f.hom i) ≫ Y.hom (i, j) = X.hom (i, j) ≫ f.hom j :=
  congrFun f.comm (i, j)

section Single

variable [DecidableEq ι] [∀ i, HasZeroMorphisms (C i)] [∀ i, HasZeroObject (C i)]

open ZeroObject

/-- The representation with the object `U` at the vertex `k` and zero elsewhere. -/
@[expose, implicit_reducible, simps hom]
noncomputable def single (T : ∀ i j, C i ⥤ C j) (k : ι) (U : C k) : FamilyRep T where
  obj := Function.update (fun _ ↦ 0) k U
  hom _ := 0

variable (T) (k : ι) (U : C k)

/-- The value of `single T k U` at `k` is `U`. -/
@[simp]
theorem single_obj_self : (single T k U).obj k = U :=
  Function.update_self (f := fun i ↦ (0 : C i)) k U

/-- The representation `single T k U` vanishes at every vertex other than `k`. -/
theorem isZero_single_obj {i : ι} (hi : i ≠ k) : IsZero ((single T k U).obj i) :=
  (isZero_zero _).of_iso (eqToIso (Function.update_of_ne hi U fun i ↦ (0 : C i)))

end Single

variable (T) (k : ι)

/-- The restriction of the family to the vertices other than `k`. -/
abbrev away (i j : {i // i ≠ k}) : C i ⥤ C j := T i j

variable [Finite ι] [HasZeroMorphisms (C k)] [HasFiniteBiproducts (C k)]

/-- The sum `⨁ i ≠ k, T i k (X i)` of all objects that map to the vertex `k`, as a functor of the
restriction of `X` to the other vertices. -/
@[expose, implicit_reducible, simps]
noncomputable def incoming : FamilyRep (away T k) ⥤ C k where
  obj X := ⨁ fun i : {i // i ≠ k} ↦ (T i k).obj (X.obj i)
  map f := biproduct.map fun i ↦ (T i k).map (f.hom i)

/-- Separate a representation into its restriction to the vertices other than `k`, its value at
`k`, and the total map `⨁ i ≠ k, T i k (X i) ⟶ X k`. The maps out of `k` are forgotten. -/
@[expose, implicit_reducible, simps]
noncomputable def sinkComma : FamilyRep T ⥤ Comma (incoming T k) (𝟭 (C k)) where
  obj X :=
    { left := { obj := fun i ↦ X.obj i, hom := fun p ↦ X.hom (p.1, p.2) }
      right := X.obj k
      hom := biproduct.desc fun i : {i // i ≠ k} ↦ X.hom (i, k) }
  map {X Y} f :=
    { left := { hom := fun i ↦ f.hom i, comm := funext fun p ↦ comm_apply f p.1 p.2 }
      right := f.hom k
      w := by
        apply biproduct.hom_ext'
        intro i
        simpa using comm_apply f i k }

section Sink

variable {T k}

private theorem faithful_sinkComma : (sinkComma T k).Faithful where
  map_injective {X Y} f g h := by
    refine hom_ext (funext fun i ↦ ?_)
    by_cases hi : i = k
    · subst i
      exact congrArg CommaMorphism.right h
    · exact congrFun (congrArg (fun q ↦ q.left.hom) h) ⟨i, hi⟩

private theorem full_sinkComma (hk : ∀ j X, IsZero ((T k j).obj X)) : (sinkComma T k).Full where
  map_surjective {X Y} g := by
    obtain ⟨f, hr, hl⟩ := exists_pi_extend k (α := fun i ↦ X.obj i ⟶ Y.obj i) g.right g.left.hom
    refine ⟨⟨f, funext fun p ↦ ?_⟩, Comma.hom_ext _ _ (hom_ext (funext hl)) hr⟩
    obtain ⟨i, j⟩ := p
    by_cases hi : i = k
    · subst i
      exact (hk j _).eq_of_src _ _
    by_cases hj : j = k
    · subst j
      have h := biproduct.ι (fun i : {i // i ≠ k} ↦ (T i k).obj (X.obj i)) ⟨i, hi⟩ ≫= g.w
      simpa [← hl, ← hr] using h
    · have h := comm_apply g.left ⟨i, hi⟩ ⟨j, hj⟩
      rw [← hl, ← hl] at h
      exact h

private theorem essSurj_sinkComma (hk : ∀ j X, IsZero ((T k j).obj X)) :
    (sinkComma T k).EssSurj where
  mem_essImage Y := by
    obtain ⟨⟨a⟩, Z, f⟩ := Y
    rename_i V
    obtain ⟨W, rfl, hV⟩ := exists_pi_extend k Z V
    obtain rfl := funext hV
    -- Fill in the structure maps into `k` and those between the other vertices.
    obtain ⟨b, -, hb⟩ := exists_pi_extend k (α := fun i ↦ (T i k).obj (W i) ⟶ W k)
      ((hk k _).to_ _)
      fun i ↦ biproduct.ι (fun i : {i // i ≠ k} ↦ (T i k).obj (W i)) i ≫ f
    choose c _ hc using fun j : {j // j ≠ k} ↦
      exists_pi_extend k (α := fun i ↦ (T i j).obj (W i) ⟶ W j) ((hk j _).to_ _) fun i ↦ a (i, j)
    obtain ⟨d, rfl, hd⟩ := exists_pi_extend k (α := fun j ↦ ∀ i, (T i j).obj (W i) ⟶ W j) b c
    refine ⟨⟨fun p ↦ d p.2 p.1⟩, ⟨Comma.isoMk (mkIso (Iso.refl _) ?_) (Iso.refl _) ?_⟩⟩
    · funext p
      simp [hd, hc]
    · apply biproduct.hom_ext'
      intro i
      simp [hb]

/-- At a sink, a representation is the same as its restriction to the other vertices together
with the total map into the sink. -/
theorem isEquivalence_sinkComma (hk : ∀ j X, IsZero ((T k j).obj X)) :
    (sinkComma T k).IsEquivalence where
  faithful := faithful_sinkComma
  full := full_sinkComma hk
  essSurj := essSurj_sinkComma hk

end Sink

omit [Finite ι] [HasZeroMorphisms (C k)] [HasFiniteBiproducts (C k)] in
/-- The data for reflecting at a vertex `k`. The families `T` and `T'` agree away from `k`, which is
a sink for `T` and a source for `T'`, and every functor `T' k i` out of the source is left adjoint
to the functor `T i k` into the sink. -/
structure VertexDuality (T T' : ∀ i j, C i ⥤ C j) (k : ι) where
  /-- The vertex `k` is a sink for `T`. -/
  isZero_sink (j : ι) (X : C k) : IsZero ((T k j).obj X)
  /-- The vertex `k` is a source for `T'`. -/
  isZero_source (i : ι) (X : C i) : IsZero ((T' i k).obj X)
  /-- The two families agree away from `k`. -/
  iso (i j : {i // i ≠ k}) : T' i j ≅ T i j
  /-- The functors out of the source are left adjoint to the functors into the sink. -/
  adj (i : {i // i ≠ k}) : T' k i ⊣ T i k

namespace VertexDuality

variable {T k} (D : VertexDuality T T' k)

/-- Separate a representation of `T'` into its value at the source `k`, its restriction to the
other vertices, and the total map `Y k ⟶ ⨁ i ≠ k, T i k (Y i)`. Its components are the adjoint
transposes of the structure maps `T' k i (Y k) ⟶ Y i`. -/
@[expose, implicit_reducible, simps]
noncomputable def sourceComma : FamilyRep T' ⥤ Comma (𝟭 (C k)) (incoming T k) where
  obj Y :=
    { left := Y.obj k
      right := { obj := fun i ↦ Y.obj i
                 hom := fun p ↦ (D.iso p.1 p.2).inv.app (Y.obj p.1) ≫ Y.hom (p.1, p.2) }
      hom := biproduct.lift fun i ↦ (D.adj i).homEquiv _ _ (Y.hom (k, i)) }
  map {X Y} f :=
    { left := f.hom k
      right := { hom := fun i ↦ f.hom i, comm := funext fun p ↦
                  ((D.iso p.1 p.2).inv.naturality_assoc (f.hom p.1) _).trans
                    ((congrArg (_ ≫ ·) (comm_apply f p.1 p.2)).trans (Category.assoc _ _ _).symm) }
      w := by
        apply biproduct.hom_ext
        intro i
        have h := comm_apply f k i
        simp [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right, h] }

private theorem faithful_sourceComma : D.sourceComma.Faithful where
  map_injective {X Y} f g h := by
    refine hom_ext (funext fun i ↦ ?_)
    by_cases hi : i = k
    · subst i
      exact congrArg CommaMorphism.left h
    · exact congrFun (congrArg (fun q ↦ q.right.hom) h) ⟨i, hi⟩

private theorem full_sourceComma : D.sourceComma.Full where
  map_surjective {X Y} g := by
    obtain ⟨f, hl, hr⟩ := exists_pi_extend k (α := fun i ↦ X.obj i ⟶ Y.obj i) g.left g.right.hom
    refine ⟨⟨f, funext fun p ↦ ?_⟩, Comma.hom_ext _ _ hl (hom_ext (funext hr))⟩
    obtain ⟨i, j⟩ := p
    by_cases hj : j = k
    · subst j
      exact (D.isZero_source i _).eq_of_src _ _
    by_cases hi : i = k
    · subst i
      have h := g.w =≫ biproduct.π (fun i : {i // i ≠ k} ↦ (T i k).obj (Y.obj i)) ⟨j, hj⟩
      apply ((D.adj ⟨j, hj⟩).homEquiv _ _).injective
      refine ((D.adj ⟨j, hj⟩).homEquiv_naturality_left _ _).trans (Eq.trans ?_
        ((D.adj ⟨j, hj⟩).homEquiv_naturality_right _ _).symm)
      simpa [← hl, ← hr] using h
    · have h := comm_apply g.right ⟨i, hi⟩ ⟨j, hj⟩
      rw [← hr, ← hr] at h
      rw [← cancel_epi ((D.iso ⟨i, hi⟩ ⟨j, hj⟩).inv.app (X.obj i))]
      simpa [← NatTrans.naturality_assoc] using h

private theorem essSurj_sourceComma : D.sourceComma.EssSurj where
  mem_essImage Y := by
    obtain ⟨Z, ⟨a⟩, f⟩ := Y
    rename_i V
    obtain ⟨W, rfl, hV⟩ := exists_pi_extend k Z V
    obtain rfl := funext hV
    obtain ⟨b, -, hb⟩ := exists_pi_extend k (α := fun j ↦ (T' k j).obj (W k) ⟶ W j)
      ((D.isZero_source k _).to_ _)
      fun j ↦ ((D.adj j).homEquiv _ _).symm
        (f ≫ biproduct.π (fun i : {i // i ≠ k} ↦ (T i k).obj (W i)) j)
    choose c _ hc using fun i : {i // i ≠ k} ↦
      exists_pi_extend k (α := fun j ↦ (T' i j).obj (W i) ⟶ W j) ((D.isZero_source i _).to_ _)
        fun j ↦ (D.iso i j).hom.app (W i) ≫ a (i, j)
    obtain ⟨d, rfl, hd⟩ := exists_pi_extend k (α := fun i ↦ ∀ j, (T' i j).obj (W i) ⟶ W j) b c
    refine ⟨⟨fun p ↦ d p.1 p.2⟩, ⟨Comma.isoMk (Iso.refl _) (mkIso (Iso.refl _) ?_) ?_⟩⟩
    · funext p
      simp [hd, hc]
    · apply biproduct.hom_ext
      intro i
      simp [hb]

/-- At a source, a representation is the same as its restriction to the other vertices together
with the total map out of the source. -/
theorem isEquivalence_sourceComma : D.sourceComma.IsEquivalence where
  faithful := D.faithful_sourceComma
  full := D.full_sourceComma
  essSurj := D.essSurj_sourceComma

/-- Reflection at a sink. The object at `k` is replaced by the kernel of the total map
`⨁ i ≠ k, T i k (X i) ⟶ X k`, and the structure maps out of `k` are the adjoint transposes of the
components of the kernel inclusion. -/
noncomputable def sinkReflection [HasKernels (C k)] : FamilyRep T ⥤ FamilyRep T' :=
  haveI := D.isEquivalence_sourceComma
  sinkComma T k ⋙ Comma.kernelFunctor (incoming T k) ⋙ D.sourceComma.inv

/-- Reflection at a source. The object at `k` is replaced by the cokernel of the total map
`Y k ⟶ ⨁ i ≠ k, T i k (Y i)`, and the structure maps into `k` are the components of the projection
to the cokernel. -/
noncomputable def sourceReflection [HasCokernels (C k)] : FamilyRep T' ⥤ FamilyRep T :=
  haveI := isEquivalence_sinkComma D.isZero_sink
  D.sourceComma ⋙ Comma.cokernelFunctor (incoming T k) ⋙ (sinkComma T k).inv

/-- The total map out of the source in the sink reflection of `X` is the kernel inclusion of the
total map of `X` into the sink, naturally in `X`. This determines `sinkReflection` up to
isomorphism. -/
noncomputable def sinkReflectionCompSourceComma [HasKernels (C k)] :
    D.sinkReflection ⋙ D.sourceComma ≅ sinkComma T k ⋙ Comma.kernelFunctor (incoming T k) :=
  haveI := D.isEquivalence_sourceComma
  Functor.isoWhiskerLeft (sinkComma T k ⋙ Comma.kernelFunctor (incoming T k))
    D.sourceComma.asEquivalence.counitIso

/-- The total map into the sink in the source reflection of `Y` is the cokernel projection of the
total map of `Y` out of the source, naturally in `Y`. This determines `sourceReflection` up to
isomorphism. -/
noncomputable def sourceReflectionCompSinkComma [HasCokernels (C k)] :
    D.sourceReflection ⋙ sinkComma T k ≅ D.sourceComma ⋙ Comma.cokernelFunctor (incoming T k) :=
  haveI := isEquivalence_sinkComma D.isZero_sink
  Functor.isoWhiskerLeft (D.sourceComma ⋙ Comma.cokernelFunctor (incoming T k))
    (sinkComma T k).asEquivalence.counitIso

/-- Reflection at a sink does not change the objects at the other vertices. -/
noncomputable def sinkReflectionEval [HasKernels (C k)] {i : ι} (hi : i ≠ k) :
    D.sinkReflection ⋙ proj _ _ ⋙ Pi.eval C i ≅ proj _ _ ⋙ Pi.eval C i :=
  Functor.isoWhiskerRight D.sinkReflectionCompSourceComma
    (Comma.snd _ _ ⋙ proj _ _ ⋙ Pi.eval _ (⟨i, hi⟩ : {i // i ≠ k}))

/-- At the reflected sink, the new object is the kernel of the total map. -/
noncomputable def sinkReflectionObjIsoKernel [HasKernels (C k)] (X : FamilyRep T) :
    (D.sinkReflection.obj X).obj k ≅
      kernel ((sinkComma T k).obj X).hom :=
  (Comma.fst _ _).mapIso (D.sinkReflectionCompSourceComma.app X)

/-- Reflection at a source does not change the objects at the other vertices. -/
noncomputable def sourceReflectionEval [HasCokernels (C k)] {i : ι} (hi : i ≠ k) :
    D.sourceReflection ⋙ proj _ _ ⋙ Pi.eval C i ≅ proj _ _ ⋙ Pi.eval C i :=
  Functor.isoWhiskerRight D.sourceReflectionCompSinkComma
    (Comma.fst _ _ ⋙ proj _ _ ⋙ Pi.eval _ (⟨i, hi⟩ : {i // i ≠ k}))

/-- At the reflected source, the new object is the cokernel of the total map. -/
noncomputable def sourceReflectionObjIsoCokernel [HasCokernels (C k)] (Y : FamilyRep T') :
    (D.sourceReflection.obj Y).obj k ≅
      cokernel (D.sourceComma.obj Y).hom :=
  (Comma.snd _ _).mapIso (D.sourceReflectionCompSinkComma.app Y)

/-- Reflection at the source is left adjoint to reflection at the sink, on all representations. -/
noncomputable def reflectionAdjunction [HasKernels (C k)] [HasCokernels (C k)] :
    D.sourceReflection ⊣ D.sinkReflection :=
  haveI := isEquivalence_sinkComma D.isZero_sink
  haveI := D.isEquivalence_sourceComma
  D.sourceComma.asEquivalence.toAdjunction.comp
    ((Comma.cokernelKernelAdjunction (incoming T k)).comp
      (sinkComma T k).asEquivalence.symm.toAdjunction)

/-- Reflection at the sink and reflection at the source restrict to inverse equivalences between
the representations of `T` whose total map into `k` is an epimorphism and the representations of
`T'` whose total map out of `k` is a monomorphism. -/
noncomputable def reflectionEquivalence [HasKernels (C k)] [HasCokernels (C k)]
    [IsNormalEpiCategory (C k)] [IsNormalMonoCategory (C k)] :
    (((MorphismProperty.epimorphisms (C k)).commaObj (incoming T k) (𝟭 (C k))).inverseImage
      (sinkComma T k)).FullSubcategory ≌
    (((MorphismProperty.monomorphisms (C k)).commaObj (𝟭 (C k)) (incoming T k)).inverseImage
      D.sourceComma).FullSubcategory :=
  haveI := isEquivalence_sinkComma D.isZero_sink
  haveI := D.isEquivalence_sourceComma
  ((sinkComma T k).asEquivalence.congrFullSubcategory rfl).trans
    ((Comma.kernelCokernelEquivalence (incoming T k)).trans
      (D.sourceComma.asEquivalence.congrFullSubcategory rfl).symm)

section Comparison

variable [HasKernels (C k)] [HasCokernels (C k)] [IsNormalEpiCategory (C k)]
  [IsNormalMonoCategory (C k)]

/-- On underlying representations, the equivalence is the reflection functor at the sink. -/
theorem reflectionEquivalence_functor_comp_ι :
    D.reflectionEquivalence.functor ⋙ ObjectProperty.ι _ =
      ObjectProperty.ι _ ⋙ D.sinkReflection :=
  (rfl)

/-- On underlying representations, the inverse is the reflection functor at the source. -/
theorem reflectionEquivalence_inverse_comp_ι :
    D.reflectionEquivalence.inverse ⋙ ObjectProperty.ι _ =
      ObjectProperty.ι _ ⋙ D.sourceReflection :=
  (rfl)

end Comparison

end VertexDuality

section Retract

variable {ι : Type w} {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
  {T T' : ∀ i j, C i ⥤ C j} {k : ι}

-- The two functors defining `FamilyRep T` are additive, so that `FamilyRep T` has zero morphisms.
private instance additive_sources [∀ i j, (T i j).Additive] :
    (Functor.pi' fun p : ι × ι ↦ Pi.eval C p.1 ⋙ T p.1 p.2).Additive where
  map_add := funext fun p ↦ (T p.1 p.2).map_add

private instance additive_targets :
    (Pi.comap C (_root_.Prod.snd : ι × ι → ι)).Additive where

private theorem isZero_of_forall [∀ i j, (T i j).Additive] (X : FamilyRep T)
    (h : ∀ i, IsZero (X.obj i)) : IsZero X :=
  (IsZero.iff_id_eq_zero X).mpr (hom_ext (funext fun i ↦ (h i).eq_of_src _ _))

variable [Finite ι] [HasFiniteBiproducts (C k)]

private instance preservesZeroMorphisms_incoming [∀ i j, (T i j).Additive] :
    (incoming T k).PreservesZeroMorphisms where
  map_zero X Y := by
    apply biproduct.hom_ext'
    intro i
    simp

/-- Reflection at a sink `k` kills the representations concentrated at `k`. -/
theorem VertexDuality.isZero_sinkReflection_obj (D : VertexDuality T T' k) [HasKernels (C k)]
    [∀ i j, (T i j).Additive] [∀ i j, (T' i j).Additive] {X : FamilyRep T}
    (hX : ∀ i ≠ k, IsZero (X.obj i)) : IsZero (D.sinkReflection.obj X) := by
  refine isZero_of_forall _ fun i ↦ ?_
  by_cases hi : i = k
  · subst i
    have h0 : IsZero ((incoming T k).obj ((sinkComma T k).obj X).left) :=
      (incoming T k).map_isZero (isZero_of_forall _ fun i ↦ hX i i.property)
    exact (IsZero.of_mono (kernel.ι _) h0).of_iso (D.sinkReflectionObjIsoKernel X)
  · exact (hX i hi).of_iso ((D.sinkReflectionEval hi).app X)

/-- Reflection at a source `k` kills the representations concentrated at `k`. -/
theorem VertexDuality.isZero_sourceReflection_obj (D : VertexDuality T T' k) [HasCokernels (C k)]
    [∀ i j, (T i j).Additive] {Y : FamilyRep T'}
    (hY : ∀ i ≠ k, IsZero (Y.obj i)) : IsZero (D.sourceReflection.obj Y) := by
  refine isZero_of_forall _ fun i ↦ ?_
  by_cases hi : i = k
  · subst i
    have h0 : IsZero ((incoming T k).obj (D.sourceComma.obj Y).right) :=
      (incoming T k).map_isZero (isZero_of_forall _ fun i ↦ hY i i.property)
    exact (IsZero.of_epi (cokernel.π _) h0).of_iso (D.sourceReflectionObjIsoCokernel Y)
  · exact (hY i hi).of_iso ((D.sourceReflectionEval hi).app Y)

/-- Let `S` be a representation concentrated at a sink `k`, such that the identity of `S k` factors
through every nonzero morphism of `C k`. The total map of `X` into `k` is an epimorphism exactly
when `S` is not a retract of `X`. -/
theorem epi_sinkComma_iff_not_retract [∀ i j, (T i j).Additive] {S : FamilyRep T}
    (hS : ∀ i ≠ k, IsZero (S.obj i)) (hk : ¬ IsZero (S.obj k))
    (h : ∀ {Y Z : C k} (g : Y ⟶ Z), g ≠ 0 →
      ∃ (i : S.obj k ⟶ Y) (p : Z ⟶ S.obj k), i ≫ g ≫ p = 𝟙 (S.obj k))
    (hT : ∀ j X, IsZero ((T k j).obj X)) (X : FamilyRep T) :
    Epi ((sinkComma T k).obj X).hom ↔ ¬ Nonempty (Retract S X) := by
  have h0 : IsZero ((sinkComma T k).obj S).left :=
    isZero_of_forall _ fun i ↦ hS i i.property
  have : HasZeroObject (FamilyRep (away T k)) := ⟨⟨_, h0⟩⟩
  have := isEquivalence_sinkComma hT
  rw [Comma.epi_iff_not_retract_atSink (incoming T k) _ (S.obj k) hk h]
  let e : (sinkComma T k).obj S ≅ Comma.atSink (incoming T k) (S.obj k) :=
    Comma.isoMk (h0.iso (isZero_zero _)) (Iso.refl _) (((incoming T k).map_isZero h0).eq_of_src _ _)
  have hF := Functor.FullyFaithful.ofFullyFaithful (sinkComma T k)
  exact not_congr ⟨fun ⟨r⟩ ↦ ⟨hF.preimageRetract ((Retract.ofIso e).trans r)⟩,
    fun ⟨r⟩ ↦ ⟨(Retract.ofIso e.symm).trans (r.map (sinkComma T k))⟩⟩

/-- Let `S` be a representation concentrated at a source `k`, such that the identity of `S k`
factors through every nonzero morphism of `C k`. The total map of `X` out of `k` is a monomorphism
exactly when `S` is not a retract of `X`. -/
theorem VertexDuality.mono_sourceComma_iff_not_retract (D : VertexDuality T T' k)
    [∀ i j, (T i j).Additive] {S : FamilyRep T'}
    (hS : ∀ i ≠ k, IsZero (S.obj i)) (hk : ¬ IsZero (S.obj k))
    (h : ∀ {Y Z : C k} (g : Y ⟶ Z), g ≠ 0 →
      ∃ (i : S.obj k ⟶ Y) (p : Z ⟶ S.obj k), i ≫ g ≫ p = 𝟙 (S.obj k)) (X : FamilyRep T') :
    Mono (D.sourceComma.obj X).hom ↔ ¬ Nonempty (Retract S X) := by
  have h0 : IsZero (D.sourceComma.obj S).right :=
    isZero_of_forall _ fun i ↦ hS i i.property
  have : HasZeroObject (FamilyRep (away T k)) := ⟨⟨_, h0⟩⟩
  have := D.isEquivalence_sourceComma
  rw [Comma.mono_iff_not_retract_atSource (incoming T k) _ (S.obj k) hk fun g hg ↦ by
    obtain ⟨i, p, hip⟩ := h g hg
    exact ⟨p, i, (Category.assoc _ _ _).trans hip⟩]
  let e : D.sourceComma.obj S ≅ Comma.atSource (incoming T k) (S.obj k) :=
    Comma.isoMk (Iso.refl _) (h0.iso (isZero_zero _))
      (((incoming T k).map_isZero (isZero_zero _)).eq_of_tgt _ _)
  have hF := Functor.FullyFaithful.ofFullyFaithful D.sourceComma
  exact not_congr ⟨fun ⟨r⟩ ↦ ⟨hF.preimageRetract ((Retract.ofIso e).trans r)⟩,
    fun ⟨r⟩ ↦ ⟨(Retract.ofIso e.symm).trans (r.map D.sourceComma)⟩⟩

end Retract

end FamilyRep

end CategoryTheory.Inserter
