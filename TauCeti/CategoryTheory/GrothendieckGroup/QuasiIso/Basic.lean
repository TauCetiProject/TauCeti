/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Shift
public import TauCeti.Algebra.Homology.HomologicalComplex.Double
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone.Basic
public import TauCeti.CategoryTheory.GrothendieckGroup.Exact
import Mathlib.Algebra.Ring.Periodic
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.HomotopyCategory.ShortExact

/-!
# `K₀` of a class of complexes modulo quasi-isomorphisms

Let `P` be a class of complexes in an abelian category. The group `TauCeti.QuasiIsoK0 P` is the free
abelian group on the isomorphism classes of complexes in `P`, modulo

* `[K₂] = [K₁] + [K₃]` for every short exact sequence `0 ⟶ K₁ ⟶ K₂ ⟶ K₃ ⟶ 0` of complexes in `P`;
* `[K] = [L]` for every quasi-isomorphism `K ⟶ L` between complexes in `P`.

For the bounded complexes of vector bundles on a scheme with homology supported on a closed subset,
this is the presentation by which Gillet and Soulé define `K₀` with supports. On a formal scheme,
the corresponding condition is that the homology is formally supported on a closed formal
subscheme, that is, locally killed by a power of its ideal sheaf (Zhang, Appendix B.1).
The second relation is not a consequence of the first: modulo short exact sequences alone, an
acyclic complex may have a nonzero class.

If `P` contains zero, then acyclic complexes have class zero. If `P` is stable under mapping cones
and the shift by one, then `[cone f] = [L] - [K]` for `f : K ⟶ L`, and every element of the group is
the class of a single complex, provided `P` is nonempty. If `P` is stable under mapping cones and
all shifts, then `[K⟦n⟧] = (-1)ⁿ [K]`.

## Main definitions

* `TauCeti.QuasiIsoK0 P`: the group, with class map `TauCeti.QuasiIsoK0.of`.
* `TauCeti.QuasiIsoK0.AdditiveInvariant P G` and `TauCeti.QuasiIsoK0.lift`: the universal property.
* `TauCeti.QuasiIsoK0.PreservesRelations P Q F` and `TauCeti.QuasiIsoK0.map`: functoriality for
  functors which respect the two families of relations, for instance the termwise extension of an
  exact functor.
* `TauCeti.QuasiIsoK0.BiadditiveInvariant.bilift` and `TauCeti.QuasiIsoK0.map₂`: the descent of
  invariants of pairs of complexes, and the biadditive map induced by a bifunctor which respects the
  relations in each variable.
* `TauCeti.QuasiIsoK0.ofLE`: the comparison `QuasiIsoK0 P →+ QuasiIsoK0 Q` for `P ≤ Q`, and
  `TauCeti.QuasiIsoK0.equivOfEq`, the isomorphism for `P = Q`.

## Main results

* `TauCeti.QuasiIsoK0.of_shortExact`, `TauCeti.QuasiIsoK0.of_eq_of_quasiIso`: the defining
  relations.
* `TauCeti.QuasiIsoK0.of_eq_zero_of_acyclic`,
  `TauCeti.QuasiIsoK0.of_mappingCone_id_eq_zero`,
  `TauCeti.QuasiIsoK0.of_mappingCone_eq_add_shift`,
  `TauCeti.QuasiIsoK0.of_mappingCone`, `TauCeti.QuasiIsoK0.of_shift`,
  `TauCeti.QuasiIsoK0.of_double`: the classes of acyclic complexes, mapping cones, shifts and
  two-term complexes.
* `TauCeti.QuasiIsoK0.of_double_eq_zero_of_isIso`, `TauCeti.QuasiIsoK0.of_double_self_eq_zero`: the
  class of a two-term complex vanishes for an isomorphism, and for an endomorphism if `P` contains
  enough complexes.
* `TauCeti.QuasiIsoK0.of_double_eq_sub`: under the same condition, the class of `X₀ ⟶ X₁` is
  `[X₁] - [X₀]`, with both terms in the degree of `X₁`.
* `TauCeti.QuasiIsoK0.of_surjective`: every element is the class of a complex.

## References

* H. Gillet and C. Soulé, *Intersection theory using Adams operations*, Invent. Math. 90 (1987),
  243–277, Section 1.
* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  863–978, Appendix B.1.
-/

public section

open CategoryTheory Limits HomologicalComplex

universe w w' w'' v v' v'' u u' u''

namespace TauCeti

variable {A : Type u} [Category.{v} A] [Abelian A] {ι : Type*} {c : ComplexShape ι}

section Relations

variable (P : ObjectProperty (HomologicalComplex A c)) [EssentiallySmall.{w} P.FullSubcategory]

/-- The relations presenting `TauCeti.QuasiIsoK0 P`: additivity on the short exact sequences of
complexes in `P`, and invariance under the quasi-isomorphisms between complexes in `P`. -/
def quasiIsoK0Relations : Set (FreeAddCommGroup (ObjectCode P.FullSubcategory)) :=
  {r | (∃ S : ShortComplex P.FullSubcategory, (S.map P.ι).ShortExact ∧ r = conflationRelation S) ∨
    ∃ (K L : P.FullSubcategory) (f : K ⟶ L), QuasiIso (P.ι.map f) ∧ r = freeOf L - freeOf K}

variable {P} in
/-- Membership in the family of relations presenting `TauCeti.QuasiIsoK0 P`. -/
@[simp]
lemma mem_quasiIsoK0Relations_iff {r : FreeAddCommGroup (ObjectCode P.FullSubcategory)} :
    r ∈ quasiIsoK0Relations P ↔
      (∃ S : ShortComplex P.FullSubcategory, (S.map P.ι).ShortExact ∧ r = conflationRelation S) ∨
        ∃ (K L : P.FullSubcategory) (f : K ⟶ L), QuasiIso (P.ι.map f) ∧ r = freeOf L - freeOf K :=
  (Iff.rfl)

/-- The Grothendieck group of a class `P` of complexes in an abelian category modulo
quasi-isomorphisms: the free abelian group on the isomorphism classes of complexes in `P`, modulo
`[K₂] = [K₁] + [K₃]` for every short exact sequence `0 ⟶ K₁ ⟶ K₂ ⟶ K₃ ⟶ 0` of complexes in `P` and
`[K] = [L]` for every quasi-isomorphism `K ⟶ L` between complexes in `P`. -/
def QuasiIsoK0 : Type w := PresentedK0 (quasiIsoK0Relations P)

instance : AddCommGroup (QuasiIsoK0 P) :=
  inferInstanceAs (AddCommGroup (PresentedK0 (quasiIsoK0Relations P)))

end Relations

namespace QuasiIsoK0

variable {P : ObjectProperty (HomologicalComplex A c)}

section Basic

variable [EssentiallySmall.{w} P.FullSubcategory]

/-- The class of a complex in `P`. -/
noncomputable def of (K : P.FullSubcategory) : QuasiIsoK0 P := PresentedK0.of K

/-- **Additivity**: the class of the middle term of a short exact sequence of complexes in `P` is
the sum of the classes of the outer terms. -/
theorem of_shortExact {S : ShortComplex (HomologicalComplex A c)} (hS : S.ShortExact)
    (h₁ : P S.X₁) (h₂ : P S.X₂) (h₃ : P S.X₃) :
    (of ⟨S.X₂, h₂⟩ : QuasiIsoK0 P) = of ⟨S.X₁, h₁⟩ + of ⟨S.X₃, h₃⟩ := by
  let T : ShortComplex P.FullSubcategory :=
    ShortComplex.mk (X₁ := ⟨S.X₁, h₁⟩) (X₂ := ⟨S.X₂, h₂⟩) (X₃ := ⟨S.X₃, h₃⟩)
      (ObjectProperty.homMk S.f) (ObjectProperty.homMk S.g) (ObjectProperty.hom_ext _ S.zero)
  have h := (map_conflationRelation_eq_zero_iff
    (PresentedK0.mk (rels := quasiIsoK0Relations P)) T).1
      (PresentedK0.mk_eq_zero_of_mem (.inl ⟨T, hS, rfl⟩))
  rwa [PresentedK0.mk_freeOf, PresentedK0.mk_freeOf, PresentedK0.mk_freeOf] at h

/-- **Invariance**: quasi-isomorphic complexes in `P` have the same class. -/
theorem of_eq_of_quasiIso {K L : HomologicalComplex A c} (f : K ⟶ L) [hf : QuasiIso f] (hK : P K)
    (hL : P L) : (of ⟨K, hK⟩ : QuasiIsoK0 P) = of ⟨L, hL⟩ := by
  have h := PresentedK0.mk_eq_zero_of_mem (rels := quasiIsoK0Relations P)
    (.inr ⟨⟨K, hK⟩, ⟨L, hL⟩, ObjectProperty.homMk f, hf, rfl⟩)
  rw [map_sub, PresentedK0.mk_freeOf, PresentedK0.mk_freeOf, sub_eq_zero] at h
  exact h.symm

/-- Isomorphic complexes in `P` have the same class. -/
theorem of_congr {K L : HomologicalComplex A c} (e : K ≅ L) (hK : P K) (hL : P L) :
    (of ⟨K, hK⟩ : QuasiIsoK0 P) = of ⟨L, hL⟩ :=
  of_eq_of_quasiIso e.hom hK hL

/-- A zero complex has class zero. -/
@[simp]
theorem of_eq_zero_of_isZero {K : HomologicalComplex A c} (hK : P K) (h : IsZero K) :
    (of ⟨K, hK⟩ : QuasiIsoK0 P) = 0 := by
  have hS : (ShortComplex.mk (0 : K ⟶ K) (𝟙 K) zero_comp).ShortExact :=
    (ShortComplex.Splitting.ofIsZeroOfIsIso _ h (inferInstanceAs (IsIso (𝟙 K)))).shortExact
  simpa using of_shortExact hS hK hK hK

/-- **An acyclic complex has class zero.** -/
theorem of_eq_zero_of_acyclic [P.ContainsZero] {K : HomologicalComplex A c} (hK : P K)
    (h : K.Acyclic) : (of ⟨K, hK⟩ : QuasiIsoK0 P) = 0 := by
  obtain ⟨Z, hZ, hPZ⟩ := P.exists_prop_of_containsZero
  have := quasiIso_of_acyclic (0 : K ⟶ Z) h fun i ↦
    ExactAt.of_isZero ((eval A c i).map_isZero hZ)
  rw [of_eq_of_quasiIso (0 : K ⟶ Z) hK hPZ, of_eq_zero_of_isZero hPZ hZ]

/-- The class of a direct sum is the sum of the classes. -/
theorem of_biprod {K L : HomologicalComplex A c} (hK : P K) (hL : P L) (hKL : P (K ⊞ L)) :
    (of ⟨K ⊞ L, hKL⟩ : QuasiIsoK0 P) = of ⟨K, hK⟩ + of ⟨L, hL⟩ :=
  of_shortExact (ShortComplex.Splitting.ofHasBinaryBiproduct K L).shortExact hK hKL hL

/-- The class of a two-term complex `X₀ ⟶ X₁` is the sum of the classes of its two terms, placed in
their degrees. In particular it does not depend on the differential. -/
theorem of_double [DecidableEq ι] {X₀ X₁ : A} (g : X₀ ⟶ X₁) {i₀ i₁ : ι} (hi₀₁ : c.Rel i₀ i₁)
    (h : i₀ ≠ i₁) (hg : P (double g hi₀₁)) (h₁ : P ((single A c i₁).obj X₁))
    (h₀ : P ((single A c i₀).obj X₀)) :
    (of ⟨_, hg⟩ : QuasiIsoK0 P) = of ⟨_, h₁⟩ + of ⟨_, h₀⟩ :=
  of_shortExact (S := doubleShortComplex g hi₀₁ h)
    (shortExact_of_degreewise_shortExact _ fun n ↦ (doubleSplitting g hi₀₁ h n).shortExact) h₁ hg h₀

/-- The two-term complex of an isomorphism has class zero. -/
theorem of_double_eq_zero_of_isIso [P.ContainsZero] {X₀ X₁ : A} (g : X₀ ⟶ X₁) [IsIso g] {i₀ i₁ : ι}
    (hi₀₁ : c.Rel i₀ i₁) (h : i₀ ≠ i₁) (hg : P (double g hi₀₁)) :
    (of ⟨_, hg⟩ : QuasiIsoK0 P) = 0 :=
  of_eq_zero_of_acyclic hg (acyclic_double_of_isIso g hi₀₁ h)

/-- The class of a two-term complex `X₀ ⟶ X₁` is the difference `[X₁] - [X₀]` of the classes of its
terms, both placed in the degree of `X₁`, if `P` also contains the two-term complex of the identity
of `X₀` and `X₀` in both degrees. -/
theorem of_double_eq_sub [DecidableEq ι] [P.ContainsZero] {X₀ X₁ : A} (g : X₀ ⟶ X₁) {i₀ i₁ : ι}
    (hi₀₁ : c.Rel i₀ i₁) (h : i₀ ≠ i₁) (hg : P (double g hi₀₁)) (hid : P (double (𝟙 X₀) hi₀₁))
    (h₁ : P ((single A c i₁).obj X₁)) (h₁' : P ((single A c i₁).obj X₀))
    (h₀ : P ((single A c i₀).obj X₀)) :
    (of ⟨_, hg⟩ : QuasiIsoK0 P) = of ⟨_, h₁⟩ - of ⟨_, h₁'⟩ := by
  have hX := of_double (𝟙 X₀) hi₀₁ h hid h₁' h₀
  rw [of_double_eq_zero_of_isIso (𝟙 X₀) hi₀₁ h hid] at hX
  rw [of_double g hi₀₁ h hg h₁ h₀, eq_neg_of_add_eq_zero_right hX.symm, sub_eq_add_neg]

/-- The two-term complex of an endomorphism `g : X ⟶ X` has class zero, if `P` also contains the
two-term complex of the identity and `X` in both degrees. -/
theorem of_double_self_eq_zero [DecidableEq ι] [P.ContainsZero] {X : A} (g : X ⟶ X) {i₀ i₁ : ι}
    (hi₀₁ : c.Rel i₀ i₁) (h : i₀ ≠ i₁) (hg : P (double g hi₀₁)) (hid : P (double (𝟙 X) hi₀₁))
    (h₁ : P ((single A c i₁).obj X)) (h₀ : P ((single A c i₀).obj X)) :
    (of ⟨_, hg⟩ : QuasiIsoK0 P) = 0 := by
  rw [of_double_eq_sub g hi₀₁ h hg hid h₁ h₁ h₀, sub_self]

/-- The classes of the complexes in `P` generate the group. -/
theorem closure_range_of :
    AddSubgroup.closure (Set.range (of : P.FullSubcategory → QuasiIsoK0 P)) = ⊤ :=
  PresentedK0.closure_range_of

/-- Induction on the classes of complexes in `P`. -/
@[elab_as_elim]
theorem induction_on {motive : QuasiIsoK0 P → Prop} (x : QuasiIsoK0 P) (zero : motive 0)
    (of : ∀ K : P.FullSubcategory, motive (QuasiIsoK0.of K))
    (add : ∀ a b, motive a → motive b → motive (a + b)) (neg : ∀ a, motive a → motive (-a)) :
    motive x :=
  PresentedK0.induction_on x zero of add neg

/-- Two homomorphisms which agree on the classes of complexes in `P` are equal. -/
@[ext]
theorem hom_ext {G : Type*} [AddMonoid G] {f g : QuasiIsoK0 P →+ G}
    (h : ∀ K : P.FullSubcategory, f (of K) = g (of K)) : f = g :=
  PresentedK0.hom_ext h

/-- The group of a class of acyclic complexes is trivial. -/
theorem subsingleton_of_forall_acyclic [P.ContainsZero]
    (h : ∀ K : HomologicalComplex A c, P K → K.Acyclic) : Subsingleton (QuasiIsoK0 P) :=
  subsingleton_of_forall_eq 0 fun x ↦ by
    induction x using induction_on with
    | zero => rfl
    | of K => exact of_eq_zero_of_acyclic K.property (h _ K.property)
    | add a b ha hb => rw [ha, hb, add_zero]
    | neg a ha => rw [ha, neg_zero]

end Basic

section Lift

variable {G : Type*} [AddCommGroup G]

variable (P) in
/-- An additive invariant of the complexes in `P`: a function which is additive on short exact
sequences of complexes in `P` and invariant under quasi-isomorphisms between them. These are the
functions which factor through `TauCeti.QuasiIsoK0 P`; see `TauCeti.QuasiIsoK0.lift`. -/
@[ext]
structure AdditiveInvariant (G : Type*) [AddCommGroup G] where
  /-- The value of the invariant on a complex in `P`. -/
  obj : P.FullSubcategory → G
  /-- The invariant is additive on short exact sequences. -/
  map_shortExact : ∀ ⦃S : ShortComplex P.FullSubcategory⦄, (S.map P.ι).ShortExact →
    obj S.X₂ = obj S.X₁ + obj S.X₃
  /-- The invariant takes the same value on quasi-isomorphic complexes. -/
  map_quasiIso : ∀ ⦃K L : P.FullSubcategory⦄ (f : K ⟶ L), QuasiIso (P.ι.map f) → obj K = obj L

variable [EssentiallySmall.{w} P.FullSubcategory]

private def AdditiveInvariant.toPresented (a : AdditiveInvariant P G) :
    PresentedK0.AdditiveInvariant (quasiIsoK0Relations P) G where
  obj := a.obj
  map_iso _ _ e := a.map_quasiIso e.hom inferInstance
  map_rel := by
    have hiso ⦃K L : P.FullSubcategory⦄ (e : K ≅ L) : a.obj K = a.obj L :=
      a.map_quasiIso e.hom inferInstance
    rintro _ (⟨S, hS, rfl⟩ | ⟨K, L, f, hf, rfl⟩)
    · rw [map_conflationRelation_eq_zero_iff, freeLift_freeOf hiso, freeLift_freeOf hiso,
        freeLift_freeOf hiso]
      exact a.map_shortExact hS
    · rw [map_sub, freeLift_freeOf hiso, freeLift_freeOf hiso, a.map_quasiIso f hf, sub_self]

/-- **The universal property**: additive invariants of the complexes in `P` with values in `G`
correspond bijectively to homomorphisms `QuasiIsoK0 P →+ G`. -/
noncomputable def lift : AdditiveInvariant P G ≃ (QuasiIsoK0 P →+ G) where
  toFun a := PresentedK0.lift a.toPresented
  invFun f :=
    { obj K := f (of K)
      map_shortExact S hS := by
        rw [← map_add]
        exact congrArg f (of_shortExact hS S.X₁.property S.X₂.property S.X₃.property)
      map_quasiIso K L g hg := congrArg f (of_eq_of_quasiIso (P.ι.map g) K.property L.property) }
  left_inv a := by ext K; exact PresentedK0.lift_of a.toPresented K
  right_inv f := hom_ext fun K ↦ PresentedK0.lift_of _ K

@[simp]
theorem lift_of (a : AdditiveInvariant P G) (K : P.FullSubcategory) : lift a (of K) = a.obj K :=
  PresentedK0.lift_of a.toPresented K

@[simp]
theorem lift_symm_apply_obj (f : QuasiIsoK0 P →+ G) (K : P.FullSubcategory) :
    (lift.symm f).obj K = f (of K) :=
  (rfl)

/-- A homomorphism with the values of an additive invariant on classes is the induced one. -/
theorem lift_unique (a : AdditiveInvariant P G) (f : QuasiIsoK0 P →+ G)
    (hf : ∀ K : P.FullSubcategory, f (of K) = a.obj K) : f = lift a :=
  hom_ext fun K ↦ by rw [hf, lift_of]

end Lift

section Map

variable {B : Type u'} [Category.{v'} B] [Abelian B] {ι' : Type*} {c' : ComplexShape ι'}
  {D : Type u''} [Category.{v''} D] [Abelian D] {ι'' : Type*} {c'' : ComplexShape ι''}
  {Q : ObjectProperty (HomologicalComplex B c')} {R : ObjectProperty (HomologicalComplex D c'')}

variable (P Q) in
/-- A functor `F` between categories of complexes respects the relations of `TauCeti.QuasiIsoK0` if
it carries complexes in `P` to complexes in `Q` and preserves the short exact sequences and the
quasi-isomorphisms between complexes in `P`. It need not be exact on all complexes: pullback of
bounded complexes of vector bundles along a morphism which is not flat is an example. -/
structure PreservesRelations (F : HomologicalComplex A c ⥤ HomologicalComplex B c')
    [F.PreservesZeroMorphisms] : Prop where
  /-- The functor carries complexes in `P` to complexes in `Q`. -/
  prop_obj ⦃K : HomologicalComplex A c⦄ (hK : P K) : Q (F.obj K)
  /-- The functor preserves the short exact sequences of complexes in `P`. -/
  shortExact ⦃S : ShortComplex (HomologicalComplex A c)⦄ (hS : S.ShortExact) (h₁ : P S.X₁)
    (h₂ : P S.X₂) (h₃ : P S.X₃) : (S.map F).ShortExact
  /-- The functor preserves the quasi-isomorphisms between complexes in `P`. -/
  quasiIso ⦃K L : HomologicalComplex A c⦄ (f : K ⟶ L) (hK : P K) (hL : P L) (hf : QuasiIso f) :
    QuasiIso (F.map f)

namespace PreservesRelations

variable {F : HomologicalComplex A c ⥤ HomologicalComplex B c'} [F.PreservesZeroMorphisms]
  {F' : HomologicalComplex B c' ⥤ HomologicalComplex D c''} [F'.PreservesZeroMorphisms]

/-- The identity respects the relations when the class of complexes is enlarged. -/
theorem id_of_le {Q : ObjectProperty (HomologicalComplex A c)} (h : P ≤ Q) :
    PreservesRelations P Q (𝟭 (HomologicalComplex A c)) where
  prop_obj _ hK := h _ hK
  shortExact _ hS _ _ _ := hS
  quasiIso _ _ _ _ _ hf := hf

/-- Functors which respect the relations compose. -/
theorem comp (hF : PreservesRelations P Q F) (hF' : PreservesRelations Q R F') :
    PreservesRelations P R (F ⋙ F') where
  prop_obj _ hK := hF'.prop_obj (hF.prop_obj hK)
  shortExact _ hS h₁ h₂ h₃ := hF'.shortExact (hF.shortExact hS h₁ h₂ h₃) (hF.prop_obj h₁)
    (hF.prop_obj h₂) (hF.prop_obj h₃)
  quasiIso _ _ f hK hL hf := hF'.quasiIso (F.map f) (hF.prop_obj hK) (hF.prop_obj hL)
    (hF.quasiIso f hK hL hf)

/-- A functor isomorphic to one which respects the relations respects them. -/
theorem of_iso [Q.IsClosedUnderIsomorphisms] (hF : PreservesRelations P Q F)
    {F₁ : HomologicalComplex A c ⥤ HomologicalComplex B c'} [F₁.PreservesZeroMorphisms]
    (e : F ≅ F₁) : PreservesRelations P Q F₁ where
  prop_obj K hK := Q.prop_of_iso (e.app K) (hF.prop_obj hK)
  shortExact S hS h₁ h₂ h₃ :=
    ShortComplex.shortExact_of_iso (S.mapNatIso e) (hF.shortExact hS h₁ h₂ h₃)
  quasiIso K L f hK hL hf :=
    have := hF.quasiIso f hK hL hf
    quasiIso_of_arrow_mk_iso (F.map f) (F₁.map f) (Arrow.isoMk (e.app K) (e.app L))

/-- The termwise extension of an exact functor respects the relations. -/
theorem mapHomologicalComplex {Q : ObjectProperty (HomologicalComplex B c)} (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (h : ∀ ⦃K⦄, P K → Q ((F.mapHomologicalComplex c).obj K)) :
    PreservesRelations P Q (F.mapHomologicalComplex c) where
  prop_obj := h
  shortExact _ hS _ _ _ := hS.map_of_exact _
  quasiIso _ _ _ _ _ _ := inferInstance

end PreservesRelations

variable [EssentiallySmall.{w} P.FullSubcategory] [EssentiallySmall.{w'} Q.FullSubcategory]
  [EssentiallySmall.{w''} R.FullSubcategory]
  {F : HomologicalComplex A c ⥤ HomologicalComplex B c'} [F.PreservesZeroMorphisms]
  {F' : HomologicalComplex B c' ⥤ HomologicalComplex D c''} [F'.PreservesZeroMorphisms]

/-- The class `[F K]`, for a functor `F` which respects the relations, as an additive invariant. -/
private noncomputable def PreservesRelations.additiveInvariant (hF : PreservesRelations P Q F) :
    AdditiveInvariant P (QuasiIsoK0 Q) where
  obj K := of ⟨F.obj K.obj, hF.prop_obj K.property⟩
  map_shortExact S hS := of_shortExact (hF.shortExact hS S.X₁.property S.X₂.property
    S.X₃.property) _ _ _
  map_quasiIso K L f hf :=
    have := hF.quasiIso (P.ι.map f) K.property L.property hf
    of_eq_of_quasiIso (F.map (P.ι.map f)) _ _

/-- The homomorphism `[K] ↦ [F K]` induced by a functor which respects the relations. -/
noncomputable def map (hF : PreservesRelations P Q F) : QuasiIsoK0 P →+ QuasiIsoK0 Q :=
  lift hF.additiveInvariant

@[simp]
theorem map_of (hF : PreservesRelations P Q F) (K : P.FullSubcategory) :
    map hF (of K) = of ⟨F.obj K.obj, hF.prop_obj K.property⟩ :=
  lift_of _ K

@[simp]
theorem map_id (h : PreservesRelations P P (𝟭 (HomologicalComplex A c))) :
    map h = AddMonoidHom.id (QuasiIsoK0 P) :=
  hom_ext fun K ↦ map_of h K

/-- The homomorphisms induced by two functors compose to the one induced by the composite. -/
@[simp]
theorem map_comp_map (hF : PreservesRelations P Q F) (hF' : PreservesRelations Q R F') :
    (map hF').comp (map hF) = map (hF.comp hF') :=
  hom_ext fun K ↦ by simp

@[simp]
theorem map_map (hF : PreservesRelations P Q F) (hF' : PreservesRelations Q R F')
    (x : QuasiIsoK0 P) : map hF' (map hF x) = map (hF.comp hF') x :=
  DFunLike.congr_fun (map_comp_map hF hF') x

/-- Isomorphic functors induce the same homomorphism. -/
theorem map_congr {F₁ : HomologicalComplex A c ⥤ HomologicalComplex B c'}
    [F₁.PreservesZeroMorphisms] (hF : PreservesRelations P Q F) (hF₁ : PreservesRelations P Q F₁)
    (e : ∀ K, P K → Nonempty (F.obj K ≅ F₁.obj K)) : map hF = map hF₁ :=
  hom_ext fun K ↦ by
    rw [map_of, map_of]
    exact of_congr (e _ K.property).some _ _

variable {P₁ P₂ P₃ : ObjectProperty (HomologicalComplex A c)}
  [EssentiallySmall.{w} P₁.FullSubcategory] [EssentiallySmall.{w'} P₂.FullSubcategory]
  [EssentiallySmall.{w''} P₃.FullSubcategory]

/-- The comparison homomorphism `[K] ↦ [K]` when the class of complexes is enlarged. -/
noncomputable def ofLE (h : P₁ ≤ P₂) : QuasiIsoK0 P₁ →+ QuasiIsoK0 P₂ :=
  map (.id_of_le h)

@[simp]
theorem ofLE_of (h : P₁ ≤ P₂) (K : P₁.FullSubcategory) :
    ofLE h (of K) = of ⟨K.obj, h _ K.property⟩ :=
  map_of _ K

@[simp]
theorem ofLE_refl (h : P₁ ≤ P₁) : ofLE h = AddMonoidHom.id (QuasiIsoK0 P₁) :=
  hom_ext fun K ↦ ofLE_of h K

@[simp]
theorem ofLE_comp_ofLE (h : P₁ ≤ P₂) (h' : P₂ ≤ P₃) :
    (ofLE h').comp (ofLE h) = ofLE (h.trans h') :=
  hom_ext fun K ↦ by simp

@[simp]
theorem ofLE_ofLE (h : P₁ ≤ P₂) (h' : P₂ ≤ P₃) (x : QuasiIsoK0 P₁) :
    ofLE h' (ofLE h x) = ofLE (h.trans h') x :=
  DFunLike.congr_fun (ofLE_comp_ofLE h h') x

/-- Equal classes of complexes have the same group. -/
noncomputable def equivOfEq (h : P₁ = P₂) : QuasiIsoK0 P₁ ≃+ QuasiIsoK0 P₂ :=
  (ofLE h.le).toAddEquiv (ofLE h.ge) (hom_ext fun K ↦ by simp) (hom_ext fun K ↦ by simp)

@[simp]
theorem equivOfEq_apply (h : P₁ = P₂) (x : QuasiIsoK0 P₁) : equivOfEq h x = ofLE h.le x := by
  rw [equivOfEq, AddMonoidHom.toAddEquiv_apply]

@[simp]
theorem equivOfEq_symm (h : P₁ = P₂) : (equivOfEq h).symm = equivOfEq h.symm :=
  (rfl)

end Map

section Biadditive

variable {B : Type u'} [Category.{v'} B] [Abelian B] {ι' : Type*} {c' : ComplexShape ι'}
  {D : Type u''} [Category.{v''} D] [Abelian D] {ι'' : Type*} {c'' : ComplexShape ι''}
  {Q : ObjectProperty (HomologicalComplex B c')} {R : ObjectProperty (HomologicalComplex D c'')}

variable (P Q) in
/-- A biadditive invariant of the complexes in `P` and `Q`: a function on pairs of complexes which,
in each variable separately, is additive on short exact sequences and invariant under
quasi-isomorphisms. These are the functions which descend to a biadditive map
`QuasiIsoK0 P →+ QuasiIsoK0 Q →+ G`; see `TauCeti.QuasiIsoK0.BiadditiveInvariant.bilift` and
`TauCeti.QuasiIsoK0.BiadditiveInvariant.bilift_unique`. -/
@[ext]
structure BiadditiveInvariant (G : Type*) [AddCommGroup G] where
  /-- The value of the invariant on a pair of complexes. -/
  obj : P.FullSubcategory → Q.FullSubcategory → G
  /-- The invariant is additive on short exact sequences in the first variable. -/
  map_shortExact₁ : ∀ ⦃S : ShortComplex P.FullSubcategory⦄, (S.map P.ι).ShortExact →
    ∀ L : Q.FullSubcategory, obj S.X₂ L = obj S.X₁ L + obj S.X₃ L
  /-- The invariant takes the same value on quasi-isomorphic complexes in the first variable. -/
  map_quasiIso₁ : ∀ ⦃K K' : P.FullSubcategory⦄ (f : K ⟶ K'), QuasiIso (P.ι.map f) →
    ∀ L : Q.FullSubcategory, obj K L = obj K' L
  /-- The invariant is additive on short exact sequences in the second variable. -/
  map_shortExact₂ : ∀ (K : P.FullSubcategory) ⦃S : ShortComplex Q.FullSubcategory⦄,
    (S.map Q.ι).ShortExact → obj K S.X₂ = obj K S.X₁ + obj K S.X₃
  /-- The invariant takes the same value on quasi-isomorphic complexes in the second variable. -/
  map_quasiIso₂ : ∀ (K : P.FullSubcategory) ⦃L L' : Q.FullSubcategory⦄ (f : L ⟶ L'),
    QuasiIso (Q.ι.map f) → obj K L = obj K L'

variable [EssentiallySmall.{w} P.FullSubcategory] [EssentiallySmall.{w'} Q.FullSubcategory]

namespace BiadditiveInvariant

variable {G : Type*} [AddCommGroup G] (a : BiadditiveInvariant P Q G)

/-- Regard a biadditive invariant as an invariant for the two presentations. -/
private def toPresented :
    PresentedK0.BiadditiveInvariant (quasiIsoK0Relations P) (quasiIsoK0Relations Q) G :=
  let left (L : Q.FullSubcategory) : AdditiveInvariant P G :=
    { obj := fun K ↦ a.obj K L
      map_shortExact _ hS := a.map_shortExact₁ hS L
      map_quasiIso _ _ f hf := a.map_quasiIso₁ f hf L }
  let right (K : P.FullSubcategory) : AdditiveInvariant Q G :=
    { obj := a.obj K
      map_shortExact _ hS := a.map_shortExact₂ K hS
      map_quasiIso _ _ f hf := a.map_quasiIso₂ K f hf }
  { obj := a.obj
    map_iso₁ := fun {_ _} e L ↦ (left L).toPresented.map_iso e
    map_iso₂ := fun K {_ _} e ↦ (right K).toPresented.map_iso e
    map_rel₁ := fun r hr L ↦ (left L).toPresented.map_rel r hr
    map_rel₂ := fun K ↦ (right K).toPresented.map_rel }

/-- Descend a biadditive invariant through both groups. -/
noncomputable def bilift : QuasiIsoK0 P →+ QuasiIsoK0 Q →+ G :=
  a.toPresented.bilift

/-- The two-variable descent evaluates on classes of complexes as the original invariant. -/
@[simp]
theorem bilift_of_of (K : P.FullSubcategory) (L : Q.FullSubcategory) :
    a.bilift (of K) (of L) = a.obj K L :=
  a.toPresented.bilift_of_of K L

/-- The two-variable descent is the unique biadditive map with the prescribed values on pairs of
classes of complexes. -/
theorem bilift_unique (b : QuasiIsoK0 P →+ QuasiIsoK0 Q →+ G)
    (hb : ∀ (K : P.FullSubcategory) (L : Q.FullSubcategory), b (of K) (of L) = a.obj K L) :
    b = a.bilift :=
  a.toPresented.bilift_unique b hb

end BiadditiveInvariant

variable [EssentiallySmall.{w''} R.FullSubcategory]
  (F : HomologicalComplex A c ⥤ HomologicalComplex B c' ⥤ HomologicalComplex D c'')
  [∀ K, (F.obj K).PreservesZeroMorphisms] [∀ L, (F.flip.obj L).PreservesZeroMorphisms]

/-- **Biadditivity**: a bifunctor `F` between categories of complexes which respects the relations
in each variable separately, when the other variable is a complex in `P` or `Q`, induces a
biadditive map `([K], [L]) ↦ [F(K, L)]`. -/
noncomputable def map₂ (h₁ : ∀ L, Q L → PreservesRelations P R (F.flip.obj L))
    (h₂ : ∀ K, P K → PreservesRelations Q R (F.obj K)) :
    QuasiIsoK0 P →+ QuasiIsoK0 Q →+ QuasiIsoK0 R :=
  BiadditiveInvariant.bilift
    { obj K L := of ⟨(F.obj K.obj).obj L.obj, (h₂ _ K.property).prop_obj L.property⟩
      map_shortExact₁ _ hS L := (h₁ _ L.property).additiveInvariant.map_shortExact hS
      map_quasiIso₁ _ _ f hf L := (h₁ _ L.property).additiveInvariant.map_quasiIso f hf
      map_shortExact₂ K _ hS := (h₂ _ K.property).additiveInvariant.map_shortExact hS
      map_quasiIso₂ K _ _ f hf := (h₂ _ K.property).additiveInvariant.map_quasiIso f hf }

@[simp]
theorem map₂_of_of (h₁ : ∀ L, Q L → PreservesRelations P R (F.flip.obj L))
    (h₂ : ∀ K, P K → PreservesRelations Q R (F.obj K)) (K : P.FullSubcategory)
    (L : Q.FullSubcategory) :
    map₂ F h₁ h₂ (of K) (of L) =
      of ⟨(F.obj K.obj).obj L.obj, (h₂ _ K.property).prop_obj L.property⟩ :=
  BiadditiveInvariant.bilift_of_of _ K L

end Biadditive

section MappingCone

variable {P : ObjectProperty (CochainComplex A ℤ)} [EssentiallySmall.{w} P.FullSubcategory]
  {K L : CochainComplex A ℤ}

/-- The class of the mapping cone of `f : K ⟶ L` is `[L] + [K⟦1⟧]`. This needs no stability of `P`,
only that the three complexes satisfy it. -/
theorem of_mappingCone_eq_add_shift (f : K ⟶ L) (hL : P L) (hK : P (K⟦(1 : ℤ)⟧))
    (hf : P (CochainComplex.mappingCone f)) :
    (of ⟨_, hf⟩ : QuasiIsoK0 P) = of ⟨L, hL⟩ + of ⟨_, hK⟩ :=
  of_shortExact (CochainComplex.mappingCone.shortExact_triangleRotateShortComplex f) hL hf hK

variable [P.IsStableUnderMappingCone]

/-- **The mapping cone of an identity has class zero**, even if `P` does not contain zero. -/
theorem of_mappingCone_id_eq_zero (hK : P K) (hK' : P (K⟦(1 : ℤ)⟧))
    (hcone : P (CochainComplex.mappingCone (𝟙 K))) :
    (of ⟨_, hcone⟩ : QuasiIsoK0 P) = 0 := by
  -- the cones of the identities of the terms of `K ⟶ cone (𝟙 K) ⟶ K⟦1⟧` form a short exact
  -- sequence of acyclic complexes, and these three have the same class
  have hS := CochainComplex.mappingCone.shortExact_triangleRotateShortComplex (𝟙 K)
  have hac (L : CochainComplex A ℤ) : (CochainComplex.mappingCone (𝟙 L)).Acyclic :=
    (CochainComplex.quasiIso_iff_acyclic_mappingCone (𝟙 L)).mp inferInstance
  have heq {L M : CochainComplex A ℤ} (hL : P L) (hM : P M) :
      (of ⟨_, P.prop_mappingCone (𝟙 L) hL hL⟩ : QuasiIsoK0 P) =
        of ⟨_, P.prop_mappingCone (𝟙 M) hM hM⟩ :=
    have := quasiIso_of_acyclic (0 : CochainComplex.mappingCone (𝟙 L) ⟶ _) (hac L) (hac M)
    of_eq_of_quasiIso 0 _ _
  have h := of_shortExact (CochainComplex.mappingCone.shortExact_mapShortComplex (𝟙 _) hS hS)
    (P.prop_mappingCone (𝟙 K) hK hK)
    (P.prop_mappingCone (𝟙 _) hcone hcone)
    (P.prop_mappingCone (𝟙 _) hK' hK')
  exact left_eq_add.mp ((heq hcone hK).symm.trans h |>.trans (congrArg _ (heq hK' hK)))

/-- **The class of a shift**: `[K⟦1⟧] = -[K]`. -/
theorem of_shift_one (hK : P K) (hK' : P (K⟦(1 : ℤ)⟧)) :
    (of ⟨K⟦(1 : ℤ)⟧, hK'⟩ : QuasiIsoK0 P) = -of ⟨K, hK⟩ := by
  have hcone := P.prop_mappingCone (𝟙 K) hK hK
  rw [eq_neg_iff_add_eq_zero, add_comm, ← of_mappingCone_eq_add_shift (𝟙 K) hK hK' hcone]
  exact of_mappingCone_id_eq_zero hK hK' hcone

/-- **The class of a mapping cone**: `[cone f] = [L] - [K]` for `f : K ⟶ L`. -/
theorem of_mappingCone [P.IsStableUnderShiftBy (1 : ℤ)] (f : K ⟶ L) (hK : P K) (hL : P L)
    (hf : P (CochainComplex.mappingCone f)) :
    (of ⟨_, hf⟩ : QuasiIsoK0 P) = of ⟨L, hL⟩ - of ⟨K, hK⟩ := by
  have hK' : P (K⟦(1 : ℤ)⟧) := P.le_shift 1 K hK
  rw [of_mappingCone_eq_add_shift f hL hK', of_shift_one hK, sub_eq_add_neg]

/-- **The class of an iterated shift**: `[K⟦n⟧] = (-1)ⁿ [K]`. -/
theorem of_shift [P.IsStableUnderShift ℤ] (n : ℤ) (hK : P K) (hK' : P (K⟦n⟧)) :
    (of ⟨K⟦n⟧, hK'⟩ : QuasiIsoK0 P) = (n.negOnePow : ℤ) • of ⟨K, hK⟩ := by
  have hP (m : ℤ) : P (K⟦m⟧) := P.le_shift m K hK
  have hsucc : Function.Antiperiodic (fun m : ℤ ↦ (of ⟨K⟦m⟧, hP m⟩ : QuasiIsoK0 P)) 1 := fun m ↦ by
    have h : P (K⟦m⟧⟦(1 : ℤ)⟧) := P.le_shift 1 _ (hP m)
    rw [← of_shift_one (hP m) h]
    exact of_congr ((shiftFunctorAdd (CochainComplex A ℤ) m 1).app K) _ _
  have hzero : (of ⟨K⟦(0 : ℤ)⟧, hP 0⟩ : QuasiIsoK0 P) = of ⟨K, hK⟩ :=
    of_congr ((shiftFunctorZero (CochainComplex A ℤ) ℤ).app K) _ _
  simpa [hzero] using hsucc.add_zsmul_eq (x := 0) n

/-- Every element is the class of a single complex: `[L] - [K]` is the class of the mapping cone of
`0 : K ⟶ L`. -/
theorem of_surjective [P.Nonempty] [P.IsStableUnderShiftBy (1 : ℤ)] :
    Function.Surjective (of : P.FullSubcategory → QuasiIsoK0 P) := by
  have hsub (K L : P.FullSubcategory) : ∃ M : P.FullSubcategory, (of M : QuasiIsoK0 P) =
      of L - of K :=
    ⟨_, of_mappingCone 0 K.property L.property
      (P.prop_mappingCone 0 K.property L.property)⟩
  have hneg (K : P.FullSubcategory) : ∃ M : P.FullSubcategory, (of M : QuasiIsoK0 P) = -of K :=
    ⟨_, of_shift_one K.property (P.le_shift 1 _ K.property)⟩
  intro x
  induction x using induction_on with
  | zero =>
    obtain ⟨K, hK⟩ := P.exists_prop_of_nonempty
    simpa using hsub ⟨K, hK⟩ ⟨K, hK⟩
  | of K => exact ⟨K, rfl⟩
  | add a b ha hb =>
    obtain ⟨K, rfl⟩ := ha
    obtain ⟨L, rfl⟩ := hb
    obtain ⟨M, hM⟩ := hneg L
    simpa [hM] using hsub M K
  | neg a ha =>
    obtain ⟨K, rfl⟩ := ha
    exact hneg K

end MappingCone

end QuasiIsoK0

end TauCeti
