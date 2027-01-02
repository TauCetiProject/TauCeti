/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.AffineSubfunctor.Basic
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Zariski.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import TauCeti.Algebra.Category.CommAlgCat.Quotient
import TauCeti.CategoryTheory.Sites.Subsheaf
import TauCeti.RingTheory.LocalRing.RingHom.Basic

/-!
# Open and closed subfunctors of a functor on the affine site

Let `F` be a presheaf on the algebraic affine site `(CommAlgCat R)ᵒᵖ`, so that `F` assigns a set
`F(A)` to every commutative `R`-algebra `A`. A subfunctor `G ⊆ F` is *open* when for every point
`x ∈ F(A)` there is an ideal `I` of `A` such that `x` lands in `G` along `φ : A ⟶ B` exactly when
the image of `I` under `φ` generates the unit ideal of `B`; it is *closed* when the condition is
instead that `φ` kills `I`. Equivalently, the pullback of `G` along the point `h_A ⟶ F` given by
`x` is the affine open `D(I)` or the affine closed `V(I)` of `h_A`.

## Main declarations

* `TauCeti.FunctorOfPoints.IsOpenSubfunctor`, `TauCeti.FunctorOfPoints.IsClosedSubfunctor`: the
  two predicates, characterized through pullbacks to points by
  `isOpenSubfunctor_iff_preimage` and `isClosedSubfunctor_iff_preimage`.
* Stability: `IsOpenSubfunctor.preimage`, `IsOpenSubfunctor.inf`, `isOpenSubfunctor_top` and their
  closed analogues; `IsClosedSubfunctor.iInf` for arbitrary intersections of closed subfunctors;
  `TauCeti.FunctorOfPoints.exists_ideal_map_mem_iInf_iff` for intersections of closed conditions
  on a functor on any category;
  `isOpenSubfunctor_openSubfunctor` and `isClosedSubfunctor_closedSubfunctor`
  for the affine subfunctors `D(I)` and `V(I)` of `h_A`. `IsOpenSubfunctor.mem_of_map_mem`: an
  open subfunctor is detected modulo a surjection with nil kernel.
  `IsClosedSubfunctor.mem_of_map_mem`: a closed subfunctor is detected after an injective
  extension of the test algebra.
* `IsClosedSubfunctor.isOpenSubfunctor_of_mem_iff`: the points none of whose values in fields lies
  in a closed subfunctor form an open subfunctor.
* `TauCeti.FunctorOfPoints.IsOpenImmersion`, `TauCeti.FunctorOfPoints.IsClosedImmersion`:
  componentwise injective maps whose range is open, respectively closed; they are monomorphisms
  (`IsOpenImmersion.mono`, `IsClosedImmersion.mono`). The map `h_(A[1/f]) ⟶ h_A` is an open
  immersion onto `D(f)` (`isOpenImmersion_yoneda_map_principalLocalizationMap`).
* `TauCeti.FunctorOfPoints.JointlySurjectiveZariski`: a family of subfunctors such that every
  point lies in some member after passing to a Zariski cover of its test algebra; it is stable
  under pullback (`JointlySurjectiveZariski.preimage`).
* Checks on the functor `A ↦ A` (`TauCeti.FunctorOfPoints.affineLine`): the units form an open
  subfunctor, `{0}` a closed one, and for nonzero `R` the nilpotents form neither.
* `TauCeti.FunctorOfPoints.idempotentComponent`: on `h_(R × R)`, the two components where the
  idempotent `(1, 0)` takes the values `0` and `1` are both open and closed
  (`isOpenSubfunctor_idempotentComponent`, `isClosedSubfunctor_idempotentComponent`) and
  Zariski-jointly surjective (`jointlySurjectiveZariski_idempotentComponent`).

## References

* M. Demazure, P. Gabriel, *Groupes algébriques I*, I.1.3.6 and I.2.4.1.
* J. C. Jantzen, *Representations of algebraic groups*, I.1.7 and I.1.12.
-/

public section

open CategoryTheory Opposite

universe u w

namespace TauCeti.FunctorOfPoints

open _root_.CommAlgCat Subfunctor TauCeti.CommAlgCat

variable {R : Type u} [CommRing R] {F F' : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type w}

/-! ### The predicates -/

/-- A subfunctor `G ⊆ F` is open when, for every point `x ∈ F(A)`, there is an ideal `I` of `A`
such that `x` lands in `G` along `φ : A ⟶ B` exactly when the image of `I` under `φ` generates
the unit ideal of `B`. -/
def IsOpenSubfunctor (G : Subfunctor F) : Prop :=
  ∀ (A : CommAlgCat.{u} R) (x : F.obj (op (op A))), ∃ I : Ideal A,
    ∀ (B : CommAlgCat.{u} R) (φ : A ⟶ B),
      F.map φ.op.op x ∈ G.obj (op (op B)) ↔ I.map (φ.hom : A →+* B) = ⊤

/-- A subfunctor `G ⊆ F` is closed when, for every point `x ∈ F(A)`, there is an ideal `I` of
`A` such that `x` lands in `G` along `φ : A ⟶ B` exactly when `φ` kills `I`. -/
def IsClosedSubfunctor (G : Subfunctor F) : Prop :=
  ∀ (A : CommAlgCat.{u} R) (x : F.obj (op (op A))), ∃ I : Ideal A,
    ∀ (B : CommAlgCat.{u} R) (φ : A ⟶ B),
      F.map φ.op.op x ∈ G.obj (op (op B)) ↔ ∀ a ∈ I, φ.hom a = 0

/-- Unfolds `TauCeti.FunctorOfPoints.IsOpenSubfunctor`. -/
theorem isOpenSubfunctor_iff (G : Subfunctor F) :
    IsOpenSubfunctor G ↔ ∀ (A : CommAlgCat.{u} R) (x : F.obj (op (op A))), ∃ I : Ideal A,
      ∀ (B : CommAlgCat.{u} R) (φ : A ⟶ B),
        F.map φ.op.op x ∈ G.obj (op (op B)) ↔ I.map (φ.hom : A →+* B) = ⊤ :=
  Iff.rfl

/-- Unfolds `TauCeti.FunctorOfPoints.IsClosedSubfunctor`. -/
theorem isClosedSubfunctor_iff (G : Subfunctor F) :
    IsClosedSubfunctor G ↔ ∀ (A : CommAlgCat.{u} R) (x : F.obj (op (op A))), ∃ I : Ideal A,
      ∀ (B : CommAlgCat.{u} R) (φ : A ⟶ B),
        F.map φ.op.op x ∈ G.obj (op (op B)) ↔ ∀ a ∈ I, φ.hom a = 0 :=
  Iff.rfl

/-- A subfunctor is open iff its pullback to every point `h_A ⟶ F` is an affine open `D(I)`. -/
theorem isOpenSubfunctor_iff_preimage {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} (G : Subfunctor F) :
    IsOpenSubfunctor G ↔ ∀ (A : CommAlgCat.{u} R) (x : F.obj (op (op A))),
      ∃ I : Ideal A, G.preimage (yonedaEquiv.symm x) = openSubfunctor A I := by
  refine forall₂_congr fun A x ↦ exists_congr fun I ↦ ?_
  rw [eq_iff_forall_op_mem]
  exact forall₂_congr fun B φ ↦ by
    simp only [Subfunctor.preimage_obj, Set.mem_preimage, yonedaEquiv_symm_app,
      TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, mem_openSubfunctor_iff]

/-- A subfunctor is closed iff its pullback to every point `h_A ⟶ F` is an affine closed
`V(I)`. -/
theorem isClosedSubfunctor_iff_preimage {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} (G : Subfunctor F) :
    IsClosedSubfunctor G ↔ ∀ (A : CommAlgCat.{u} R) (x : F.obj (op (op A))),
      ∃ I : Ideal A, G.preimage (yonedaEquiv.symm x) = closedSubfunctor A I := by
  refine forall₂_congr fun A x ↦ exists_congr fun I ↦ ?_
  rw [eq_iff_forall_op_mem]
  exact forall₂_congr fun B φ ↦ by
    simp only [Subfunctor.preimage_obj, Set.mem_preimage, yonedaEquiv_symm_app,
      TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, mem_closedSubfunctor_iff]

/-! ### Stability -/

/-- The whole functor is an open subfunctor. -/
theorem isOpenSubfunctor_top : IsOpenSubfunctor (⊤ : Subfunctor F) :=
  fun _ _ ↦ ⟨⊤, fun _ _ ↦ iff_of_true trivial (Ideal.map_top _)⟩

/-- The whole functor is a closed subfunctor. -/
theorem isClosedSubfunctor_top : IsClosedSubfunctor (⊤ : Subfunctor F) :=
  fun _ _ ↦ ⟨⊥, fun _ φ ↦ iff_of_true trivial fun a ha ↦ by
    rw [(Submodule.mem_bot _).1 ha, map_zero]⟩

/-- The intersection of two open subfunctors is open: at a point it is `D(I * J)`. -/
theorem IsOpenSubfunctor.inf {G G' : Subfunctor F} (hG : IsOpenSubfunctor G)
    (hG' : IsOpenSubfunctor G') : IsOpenSubfunctor (G ⊓ G') := by
  intro A x
  obtain ⟨I, hI⟩ := hG A x
  obtain ⟨J, hJ⟩ := hG' A x
  refine ⟨I * J, fun B φ ↦ ?_⟩
  rw [Subfunctor.min_obj, Set.mem_inter_iff, hI, hJ, ← mem_openSubfunctor_iff (I := I * J) φ,
    openSubfunctor_mul, Subfunctor.min_obj, Set.mem_inter_iff, mem_openSubfunctor_iff,
    mem_openSubfunctor_iff]

/-- **Intersections of closed conditions are closed.** Let `F` be a functor on any category and
`x ∈ F(X)`, and let `J f` be an ideal of a fixed ring `A` for every map `f : X ⟶ Y`. For functors on
a category of rings over `X` this is the kernel of `f`. Suppose that for each subfunctor `G i` there
is an ideal `I i` of `A` such that `f` carries `x` into `G i` exactly when `I i ≤ J f`. Then the
ideal `⨆ i, I i` has this property for `⨅ i, G i`. -/
theorem exists_ideal_map_mem_iInf_iff {C : Type*} [Category* C] {F : C ⥤ Type*} {ι : Sort*}
    {G : ι → Subfunctor F} {X : C} {x : F.obj X} {A : Type*} [Semiring A]
    {J : ∀ ⦃Y : C⦄, (X ⟶ Y) → Ideal A}
    (hG : ∀ i, ∃ I : Ideal A, ∀ {Y : C} (f : X ⟶ Y), F.map f x ∈ (G i).obj Y ↔ I ≤ J f) :
    ∃ I : Ideal A, ∀ {Y : C} (f : X ⟶ Y), F.map f x ∈ (⨅ i, G i).obj Y ↔ I ≤ J f := by
  choose I hI using hG
  exact ⟨⨆ i, I i, fun f ↦ by simp only [Subfunctor.iInf_obj, Set.mem_iInter, hI, iSup_le_iff]⟩

/-- The intersection of two closed conditions is closed: this is the binary case of
`TauCeti.FunctorOfPoints.exists_ideal_map_mem_iInf_iff`. -/
theorem exists_ideal_map_mem_inf_iff {C : Type*} [Category* C] {F : C ⥤ Type*}
    {G G' : Subfunctor F} {X : C} {x : F.obj X} {A : Type*} [Semiring A]
    {J : ∀ ⦃Y : C⦄, (X ⟶ Y) → Ideal A}
    (hG : ∃ I : Ideal A, ∀ {Y : C} (f : X ⟶ Y), F.map f x ∈ G.obj Y ↔ I ≤ J f)
    (hG' : ∃ I : Ideal A, ∀ {Y : C} (f : X ⟶ Y), F.map f x ∈ G'.obj Y ↔ I ≤ J f) :
    ∃ I : Ideal A, ∀ {Y : C} (f : X ⟶ Y), F.map f x ∈ (G ⊓ G').obj Y ↔ I ≤ J f := by
  rw [inf_eq_iInf]
  exact exists_ideal_map_mem_iInf_iff (Bool.forall_bool.2 ⟨hG', hG⟩)

/-- The intersection of a family of closed subfunctors is closed: at a point it is `V(⨆ Iᵢ)`. -/
theorem IsClosedSubfunctor.iInf {ι : Sort*} {G : ι → Subfunctor F}
    (hG : ∀ i, IsClosedSubfunctor (G i)) : IsClosedSubfunctor (⨅ i, G i) := by
  intro A x
  have hker {B : CommAlgCat.{u} R} (φ : A ⟶ B) (I : Ideal A) :
      (∀ a ∈ I, φ.hom a = 0) ↔ I ≤ RingHom.ker (φ.hom : A →+* B) :=
    (mem_closedSubfunctor_iff φ).symm.trans (mem_closedSubfunctor_iff_le_ker φ)
  -- `F` is a functor on the double opposite category, where every map `f` is `f.unop.unop.op.op`.
  obtain ⟨I, hI⟩ := exists_ideal_map_mem_iInf_iff (x := x)
    (J := fun Y f ↦ RingHom.ker (f.unop.unop.hom : A →+* Y.unop.unop)) fun i ↦
      (hG i A x).imp fun I hI Y f ↦ by
        simpa only [Opposite.op_unop, Quiver.Hom.op_unop, hker] using hI Y.unop.unop f.unop.unop
  exact ⟨I, fun B φ ↦ (hI φ.op.op).trans (hker φ I).symm⟩

/-- The intersection of two closed subfunctors is closed: at a point it is `V(I ⊔ J)`. -/
theorem IsClosedSubfunctor.inf {G G' : Subfunctor F} (hG : IsClosedSubfunctor G)
    (hG' : IsClosedSubfunctor G') : IsClosedSubfunctor (G ⊓ G') := by
  rw [inf_eq_iInf]
  exact .iInf (Bool.forall_bool.2 ⟨hG', hG⟩)

/-- Let `G` be a closed subfunctor of `F`, and let `H` consist of the points none of whose values in
fields lies in `G`. Then `H` is open: for a point `x ∈ F(A)` and the ideal `J` of `A` cutting out
where `x` lies in `G`, a map `A ⟶ B` lands in `H` exactly when no map from `B` to a field kills `J`,
that is, when `J` generates the unit ideal of `B`. -/
theorem IsClosedSubfunctor.isOpenSubfunctor_of_mem_iff {G H : Subfunctor F}
    (hG : IsClosedSubfunctor G)
    (hH : ∀ (A : CommAlgCat.{u} R) (x : F.obj (op (op A))), x ∈ H.obj (op (op A)) ↔
      ∀ (K : CommAlgCat.{u} R) (φ : A ⟶ K), IsField K → F.map φ.op.op x ∉ G.obj (op (op K))) :
    IsOpenSubfunctor H := by
  refine (isOpenSubfunctor_iff _).2 fun A x ↦ ?_
  obtain ⟨J, hJ⟩ := (isClosedSubfunctor_iff _).1 hG A x
  refine ⟨J, fun B φ ↦ ?_⟩
  rw [Ideal.map_eq_top_iff_forall_isField_not_le_ker, hH]
  refine forall₃_congr fun K ψ _ ↦ not_congr ?_
  rw [← Functor.map_comp_apply, ← op_comp, ← op_comp, hJ]
  exact ⟨fun h a ha ↦ RingHom.mem_ker.2 (h a ha), fun h a ha ↦ RingHom.mem_ker.1 (h ha)⟩

/-- The pullback of an open subfunctor along any morphism of presheaves is open. -/
theorem IsOpenSubfunctor.preimage {G : Subfunctor F} (hG : IsOpenSubfunctor G) (p : F' ⟶ F) :
    IsOpenSubfunctor (G.preimage p) := by
  intro A x
  obtain ⟨I, hI⟩ := hG A (p.app _ x)
  refine ⟨I, fun B φ ↦ ?_⟩
  rw [← hI, Subfunctor.preimage_obj, Set.mem_preimage, ← NatTrans.naturality_apply]

/-- The pullback of a closed subfunctor along any morphism of presheaves is closed. -/
theorem IsClosedSubfunctor.preimage {G : Subfunctor F} (hG : IsClosedSubfunctor G)
    (p : F' ⟶ F) : IsClosedSubfunctor (G.preimage p) := by
  intro A x
  obtain ⟨I, hI⟩ := hG A (p.app _ x)
  refine ⟨I, fun B φ ↦ ?_⟩
  rw [← hI, Subfunctor.preimage_obj, Set.mem_preimage, ← NatTrans.naturality_apply]

/-- An open subfunctor contains every point whose image along a surjection with nil kernel lies in
it: units lift along nilpotent thickenings. -/
theorem IsOpenSubfunctor.mem_of_map_mem {G : Subfunctor F} (hG : IsOpenSubfunctor G)
    {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (hφ : Function.Surjective φ.hom)
    (hker : RingHom.ker (φ.hom : A →+* B) ≤ nilradical A) {x : F.obj (op (op A))}
    (hx : F.map φ.op.op x ∈ G.obj (op (op B))) : x ∈ G.obj (op (op A)) := by
  obtain ⟨I, hI⟩ := (isOpenSubfunctor_iff G).1 hG A x
  have hId : x ∈ G.obj (op (op A)) ↔ I = ⊤ := by simpa using hI A (𝟙 A)
  obtain ⟨i, hi, hi1⟩ := (Ideal.mem_map_iff_of_surjective _ hφ).1
    (((hI B φ).1 hx).symm ▸ Submodule.mem_top : (1 : B) ∈ I.map (φ.hom : A →+* B))
  have := (φ.hom : A →+* B).isLocalHom_of_surjective_of_isNilpotent_ker hφ fun a ha ↦
    mem_nilradical.1 (hker (RingHom.mem_ker.2 ha))
  exact hId.2 (Ideal.eq_top_of_isUnit_mem _ hi
    (isUnit_of_map_unit (φ.hom : A →+* B) i (hi1 ▸ isUnit_one)))

/-- A closed subfunctor contains every point whose image under an injective homomorphism lies in
it. -/
theorem IsClosedSubfunctor.mem_of_map_mem {G : Subfunctor F} (hG : IsClosedSubfunctor G)
    {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (hφ : Function.Injective φ.hom) {x : F.obj (op (op A))}
    (hx : F.map φ.op.op x ∈ G.obj (op (op B))) : x ∈ G.obj (op (op A)) := by
  obtain ⟨I, hI⟩ := (isClosedSubfunctor_iff G).1 hG A x
  have hId : x ∈ G.obj (op (op A)) ↔ ∀ a ∈ I, a = 0 := by simpa using hI A (𝟙 A)
  exact hId.2 fun a ha ↦ (map_eq_zero_iff φ.hom hφ).1 ((hI B φ).1 hx a ha)

/-- The affine open `D(I)` is an open subfunctor of `h_A`. -/
theorem isOpenSubfunctor_openSubfunctor (A : CommAlgCat.{u} R) (I : Ideal A) :
    IsOpenSubfunctor (openSubfunctor A I) := by
  rw [isOpenSubfunctor_iff_preimage]
  intro A' ψ
  exact ⟨I.map (ψ.unop.hom : A →+* A'), preimage_openSubfunctor ψ.unop I⟩

/-- The affine closed `V(I)` is a closed subfunctor of `h_A`. -/
theorem isClosedSubfunctor_closedSubfunctor (A : CommAlgCat.{u} R) (I : Ideal A) :
    IsClosedSubfunctor (closedSubfunctor A I) := by
  rw [isClosedSubfunctor_iff_preimage]
  intro A' ψ
  exact ⟨I.map (ψ.unop.hom : A →+* A'), preimage_closedSubfunctor ψ.unop I⟩

/-! ### Immersions and Zariski-jointly surjective families -/

/-- An open immersion of presheaves is a componentwise injective morphism whose range is an open
subfunctor. -/
structure IsOpenImmersion (p : F' ⟶ F) : Prop where
  injective (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) : Function.Injective (p.app X)
  isOpenSubfunctor_range : IsOpenSubfunctor (Subfunctor.range p)

/-- A closed immersion of presheaves is a componentwise injective morphism whose range is a
closed subfunctor. -/
structure IsClosedImmersion (p : F' ⟶ F) : Prop where
  injective (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) : Function.Injective (p.app X)
  isClosedSubfunctor_range : IsClosedSubfunctor (Subfunctor.range p)

/-- An open immersion is a monomorphism. -/
theorem IsOpenImmersion.mono {p : F' ⟶ F} (hp : IsOpenImmersion p) : Mono p :=
  have (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) : Mono (p.app X) := (mono_iff_injective _).2 (hp.injective X)
  NatTrans.mono_of_mono_app p

/-- A closed immersion is a monomorphism. -/
theorem IsClosedImmersion.mono {p : F' ⟶ F} (hp : IsClosedImmersion p) : Mono p :=
  have (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) : Mono (p.app X) := (mono_iff_injective _).2 (hp.injective X)
  NatTrans.mono_of_mono_app p

/-- The inclusion of an open subfunctor is an open immersion. -/
theorem IsOpenSubfunctor.isOpenImmersion_ι {G : Subfunctor F} (hG : IsOpenSubfunctor G) :
    IsOpenImmersion G.ι where
  injective _ := Subtype.val_injective
  isOpenSubfunctor_range := by rwa [Subfunctor.range_ι]

/-- The inclusion of a closed subfunctor is a closed immersion. -/
theorem IsClosedSubfunctor.isClosedImmersion_ι {G : Subfunctor F} (hG : IsClosedSubfunctor G) :
    IsClosedImmersion G.ι where
  injective _ := Subtype.val_injective
  isClosedSubfunctor_range := by rwa [Subfunctor.range_ι]

/-- The map `h_(A[1/f]) ⟶ h_A` induced by the principal localization `A ⟶ A[1/f]` is an open
immersion onto the principal open `D(f)`. -/
theorem isOpenImmersion_yoneda_map_principalLocalizationMap (A : CommAlgCat.{u} R) (f : A) :
    IsOpenImmersion (yoneda.map (principalLocalizationMap A f).op) where
  injective _ := (mono_iff_injective _).1 inferInstance
  isOpenSubfunctor_range := by
    rw [← openSubfunctor_span_singleton_eq_range]
    exact isOpenSubfunctor_openSubfunctor A _

/-- A family of subfunctors is Zariski-jointly surjective when every point `x ∈ F(A)` lies in some
member after restriction along each map of a Zariski covering sieve of `A`: the inclusion of the
presheaf union `⨆ i, U i` is locally surjective for the Zariski topology. At the zero algebra the
empty sieve covers, so the condition is vacuous there. -/
def JointlySurjectiveZariski {ι : Type*} (U : ι → Subfunctor F) : Prop :=
  Presheaf.IsLocallySurjective (zariskiTopology R) (⨆ i, U i).ι

/-- A family is Zariski-jointly surjective iff the Zariski sheafification of its presheaf union is
the whole functor. -/
theorem jointlySurjectiveZariski_iff_sheafify_iSup_eq_top {ι : Type*} (U : ι → Subfunctor F) :
    JointlySurjectiveZariski U ↔ (⨆ i, U i).sheafify (zariskiTopology R) = ⊤ := by
  rw [JointlySurjectiveZariski, Presheaf.isLocallySurjective_iff_range_sheafify_eq_top',
    Subfunctor.range_ι]

/-- A family is Zariski-jointly surjective iff, for every point `x ∈ F(A)`, the sieve of maps along
which `x` lands in the presheaf union is a Zariski covering sieve. -/
theorem jointlySurjectiveZariski_iff_sieveOfSection {ι : Type*} (U : ι → Subfunctor F) :
    JointlySurjectiveZariski U ↔ ∀ (A : CommAlgCat.{u} R) (x : F.obj (op (op A))),
      (⨆ i, U i).sieveOfSection x ∈ zariskiTopology R (op A) := by
  rw [jointlySurjectiveZariski_iff_sheafify_iSup_eq_top, eq_top_iff, Subfunctor.le_def]
  refine ⟨fun h A x ↦ h (op (op A)) (Set.mem_univ x), fun h X x _ ↦ ?_⟩
  induction X using Opposite.rec with | op X => ?_
  induction X using Opposite.rec with | op A => ?_
  exact h A x

/-- A family is Zariski-jointly surjective iff every point `x ∈ F(A)` admits a principal
localization cover `A ⟶ A[1/fₖ]` of `A` along each member of which `x` lands in some `U i`. -/
theorem jointlySurjectiveZariski_iff {ι : Type*} (U : ι → Subfunctor F) :
    JointlySurjectiveZariski U ↔ ∀ (A : CommAlgCat.{u} R) (x : F.obj (op (op A))),
      ∃ (n : ℕ) (f : Fin n → A), Ideal.span (Set.range f) = ⊤ ∧
        ∀ k, ∃ i, F.map (principalLocalizationMap A (f k)).op.op x ∈
          (U i).obj (op (op (of R (Localization.Away (f k))))) := by
  rw [jointlySurjectiveZariski_iff_sieveOfSection]
  refine forall₂_congr fun A x ↦ ?_
  rw [mem_zariskiTopology_iff]
  exact exists₂_congr fun n f ↦ and_congr_right fun _ ↦ forall_congr' fun k ↦
    Subfunctor.mem_sieveOfSection_iSup_iff _ _

/-- The pullback of a Zariski-jointly surjective family along any morphism of presheaves is
Zariski-jointly surjective. -/
theorem JointlySurjectiveZariski.preimage {ι : Type*} {U : ι → Subfunctor F}
    (hU : JointlySurjectiveZariski U) (p : F' ⟶ F) :
    JointlySurjectiveZariski fun i ↦ (U i).preimage p := by
  rw [jointlySurjectiveZariski_iff_sieveOfSection] at hU ⊢
  intro A x
  refine (zariskiTopology R).superset_covering (fun B g hg ↦ ?_) (hU A (p.app _ x))
  obtain ⟨i, hi⟩ := (Subfunctor.mem_sieveOfSection_iSup_iff _ _).1 hg
  exact (Subfunctor.mem_sieveOfSection_iSup_iff _ _).2
    ⟨i, by rwa [Subfunctor.preimage_obj, Set.mem_preimage, NatTrans.naturality_apply]⟩

/-! ### Checks on the affine line -/

variable (R) in
/-- The affine line `A ↦ A`, the forgetful functor on the affine site. -/
abbrev affineLine : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u :=
  unopUnop _ ⋙ forget (CommAlgCat.{u} R)

/-- The action of the affine line on a map is the map itself. -/
@[simp]
theorem affineLine_map_op_op {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (a : A) :
    (affineLine R).map φ.op.op a = φ.hom a :=
  rfl

variable (R) in
/-- The subfunctor of units `A ↦ Aˣ` of the affine line. -/
def unitsSubfunctor : Subfunctor (affineLine R) where
  obj A := {a : (A.unop.unop : Type u) | IsUnit a}
  map φ _ ha := ha.map φ.unop.unop.hom

variable (R) in
/-- The subfunctor `A ↦ {0}` of the affine line. -/
def zeroSubfunctor : Subfunctor (affineLine R) where
  obj A := {a : (A.unop.unop : Type u) | a = 0}
  map φ a ha := by
    simp only [Set.mem_preimage] at ha ⊢
    rw [ha]
    exact map_zero φ.unop.unop.hom

variable (R) in
/-- The subfunctor of nilpotents `A ↦ nilradical A` of the affine line. -/
def nilpotentSubfunctor : Subfunctor (affineLine R) where
  obj A := {a : (A.unop.unop : Type u) | IsNilpotent a}
  map φ _ ha := IsNilpotent.map ha φ.unop.unop.hom

@[simp]
theorem mem_unitsSubfunctor_iff {A : CommAlgCat.{u} R} (a : A) :
    a ∈ (unitsSubfunctor R).obj (op (op A)) ↔ IsUnit a :=
  Iff.rfl

@[simp]
theorem mem_zeroSubfunctor_iff {A : CommAlgCat.{u} R} (a : A) :
    a ∈ (zeroSubfunctor R).obj (op (op A)) ↔ a = 0 :=
  Iff.rfl

@[simp]
theorem mem_nilpotentSubfunctor_iff {A : CommAlgCat.{u} R} (a : A) :
    a ∈ (nilpotentSubfunctor R).obj (op (op A)) ↔ IsNilpotent a :=
  Iff.rfl

/-- The units form an open subfunctor of the affine line: at `a ∈ A` it is `D(a)`. -/
theorem isOpenSubfunctor_unitsSubfunctor : IsOpenSubfunctor (unitsSubfunctor R) :=
  fun _ a ↦ ⟨Ideal.span {a}, fun _ φ ↦ by
    rw [affineLine_map_op_op, mem_unitsSubfunctor_iff, Ideal.map_span, Set.image_singleton,
      Ideal.span_singleton_eq_top, RingHom.coe_coe]⟩

/-- `{0}` is a closed subfunctor of the affine line: at `a ∈ A` it is `V(a)`. -/
theorem isClosedSubfunctor_zeroSubfunctor : IsClosedSubfunctor (zeroSubfunctor R) :=
  fun _ a ↦ ⟨Ideal.span {a}, fun _ φ ↦ by
    rw [affineLine_map_op_op, mem_zeroSubfunctor_iff]
    refine ⟨fun h b hb ↦ ?_, fun h ↦ h a (Ideal.subset_span rfl)⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_mul, h, mul_zero]⟩

/-- For nonzero `R`, the nilpotents do not form a closed subfunctor of the affine line. -/
theorem not_isClosedSubfunctor_nilpotentSubfunctor [Nontrivial R] :
    ¬ IsClosedSubfunctor (nilpotentSubfunctor R) := by
  intro h
  let A := of R (Polynomial R)
  obtain ⟨I, hI⟩ := h A (Polynomial.X : Polynomial R)
  have hI' (B : CommAlgCat.{u} R) (φ : A ⟶ B) :
      IsNilpotent (φ.hom Polynomial.X) ↔ ∀ a ∈ I, φ.hom a = 0 := by
    rw [← hI, affineLine_map_op_op, mem_nilpotentSubfunctor_iff]
  -- `X` is nilpotent in every `R[X] ⧸ (Xⁿ)`, so `I ⊆ (Xⁿ)` for all `n`, hence `I = 0`.
  have hI0 : ∀ a ∈ I, a = 0 := by
    intro a ha
    by_contra ha0
    let n := a.natDegree + 1
    let q := quotientMk (A := A) (Ideal.span {Polynomial.X ^ n})
    have hq : IsNilpotent (q.hom (Polynomial.X : Polynomial R)) := by
      refine ⟨n, ?_⟩
      rw [← map_pow, quotientMk_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    have := (hI' _ q).1 hq a ha
    rw [quotientMk_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at this
    have := (Polynomial.monic_X_pow n).natDegree_le_of_dvd ha0 this
    rw [Polynomial.natDegree_X_pow] at this
    omega
  -- But `X` is not nilpotent in `R[X]` itself.
  obtain ⟨n, hn⟩ := (hI' _ (𝟙 A)).2 fun a ha ↦ by rw [hI0 a ha, map_zero]
  exact (Polynomial.monic_X_pow n).ne_zero hn

/-- For nonzero `R`, the nilpotents do not form an open subfunctor of the affine line. -/
theorem not_isOpenSubfunctor_nilpotentSubfunctor [Nontrivial R] :
    ¬ IsOpenSubfunctor (nilpotentSubfunctor R) := by
  intro h
  let A := of R (Polynomial R)
  obtain ⟨I, hI⟩ := h A (Polynomial.X : Polynomial R)
  have hI' (B : CommAlgCat.{u} R) (φ : A ⟶ B) :
      IsNilpotent (φ.hom Polynomial.X) ↔ I.map (φ.hom : A →+* B) = ⊤ := by
    rw [← hI, affineLine_map_op_op, mem_nilpotentSubfunctor_iff]
  -- Evaluating at `0` kills `X`, so `I` maps onto `R`, and contains some `a` with `a(0) = 1`.
  let ev : A ⟶ of R R := ofHom (Polynomial.aeval (0 : R))
  have hev := (hI' _ ev).1 ⟨1, by rw [pow_one]; exact Polynomial.aeval_X (0 : R)⟩
  have hsurj : Function.Surjective ev.hom := fun r ↦ ⟨Polynomial.C r, by
    rw [hom_ofHom, Polynomial.aeval_C, Algebra.algebraMap_self_apply]⟩
  obtain ⟨a, haI, ha⟩ := (Ideal.mem_map_iff_of_surjective (ev.hom : A →+* of R R) hsurj).1
    (hev ▸ Submodule.mem_top : (1 : R) ∈ I.map (ev.hom : A →+* of R R))
  -- Along `R[X] ⟶ R[X][1/a]` the ideal `I` becomes the unit ideal, so `X` would be nilpotent
  -- there: `aᵐ Xⁿ = 0` in `R[X]`, which is impossible as `a(0) = 1`.
  have hloc := (hI' _ (principalLocalizationMap A a)).2 <|
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ haI) <| by
      rw [RingHom.coe_coe, principalLocalizationMap_hom_apply]
      exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a
  obtain ⟨n, hn⟩ := hloc
  rw [← map_pow, principalLocalizationMap_hom_apply,
    IsLocalization.map_eq_zero_iff (Submonoid.powers a)] at hn
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := hn
  have ha0 : Polynomial.eval 0 (a : Polynomial R) = 1 := by
    rw [RingHom.coe_coe, hom_ofHom] at ha
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_aeval_zero, ha]
  have := congrArg (Polynomial.eval 0) (Polynomial.mul_X_pow_eq_zero hm)
  rw [Polynomial.eval_pow, ha0, one_pow, Polynomial.eval_zero] at this
  exact one_ne_zero this

/-! ### Idempotent components of `h_(R × R)` -/

section Idempotent

variable (R) in
/-- The components of `h_(R × R)` where the idempotent `(1, 0)` takes the value `0` (for
`b = false`, the closed subfunctor `V((1, 0))`) or `1` (for `b = true`, `V((0, 1))`). -/
def idempotentComponent (b : Bool) : Subfunctor (yoneda.obj (op (of R (R × R)))) :=
  closedSubfunctor (of R (R × R))
    (Ideal.span {if b then ((0 : R), (1 : R)) else ((1 : R), (0 : R))})

/-- A point `φ : R × R ⟶ B` lies in the component `b` iff it kills `(1, 0)` (for `b = false`) or
`(0, 1)` (for `b = true`). -/
@[simp]
theorem mem_idempotentComponent_iff (b : Bool) {B : CommAlgCat.{u} R} (φ : of R (R × R) ⟶ B) :
    φ.op ∈ (idempotentComponent R b).obj (op (op B)) ↔
      φ.hom (if b then ((0 : R), (1 : R)) else ((1 : R), (0 : R))) = 0 :=
  mem_closedSubfunctor_span_singleton_iff φ

/-- For a map `φ : R × R ⟶ B`, the images of the idempotents `(1, 0)` and `(0, 1)` sum to `1`
and multiply to `0`. -/
private theorem prod_idempotents {B : CommAlgCat.{u} R} (φ : of R (R × R) ⟶ B) :
    φ.hom ((1 : R), (0 : R)) + φ.hom ((0 : R), (1 : R)) = 1 ∧
      φ.hom ((1 : R), (0 : R)) * φ.hom ((0 : R), (1 : R)) = 0 := by
  simp [← map_add, ← map_mul, Prod.mk_one_one, Prod.mk_zero_zero]

/-- Each idempotent component of `h_(R × R)` is also an affine open: `V((1, 0)) = D((0, 1))` and
`V((0, 1)) = D((1, 0))`. -/
theorem idempotentComponent_eq_openSubfunctor (b : Bool) :
    idempotentComponent R b = openSubfunctor (of R (R × R))
      (Ideal.span {if b then ((1 : R), (0 : R)) else ((0 : R), (1 : R))}) := by
  refine eq_iff_forall_op_mem.2 fun B φ ↦ ?_
  rw [mem_idempotentComponent_iff, mem_openSubfunctor_span_singleton_iff]
  obtain ⟨hsum, hmul⟩ := prod_idempotents φ
  -- In both cases `e` and `1 - e` are the two images; `e = 0` iff `1 - e` is a unit.
  have key (e e' : B) (hs : e + e' = 1) (hm : e * e' = 0) : e = 0 ↔ IsUnit e' := by
    refine ⟨fun he ↦ ?_, fun he' ↦ ?_⟩
    · rw [he, zero_add] at hs
      rw [hs]
      exact isUnit_one
    · simpa using (he'.mul_left_eq_zero).1 hm
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact key _ _ hsum hmul
  · simp only [↓reduceIte]
    exact key _ _ (by rw [add_comm, hsum]) (by rw [mul_comm, hmul])

/-- Each idempotent component of `h_(R × R)` is open. -/
theorem isOpenSubfunctor_idempotentComponent (b : Bool) :
    IsOpenSubfunctor (idempotentComponent R b) := by
  rw [idempotentComponent_eq_openSubfunctor]
  exact isOpenSubfunctor_openSubfunctor _ _

/-- Each idempotent component of `h_(R × R)` is closed. -/
theorem isClosedSubfunctor_idempotentComponent (b : Bool) :
    IsClosedSubfunctor (idempotentComponent R b) :=
  isClosedSubfunctor_closedSubfunctor (of R (R × R)) _

/-- The two idempotent components of `h_(R × R)` are Zariski-jointly surjective: a point
`φ : R × R ⟶ B` lies in the component `V((0, 1))` over `B[1/φ (1, 0)]` and in `V((1, 0))` over
`B[1/φ (0, 1)]`. -/
theorem jointlySurjectiveZariski_idempotentComponent :
    JointlySurjectiveZariski (idempotentComponent R) := by
  rw [jointlySurjectiveZariski_iff]
  intro B x
  obtain ⟨φ, rfl⟩ : ∃ φ : of R (R × R) ⟶ B, φ.op = x := ⟨x.unop, Quiver.Hom.op_unop x⟩
  obtain ⟨hsum, hmul⟩ := prod_idempotents φ
  refine ⟨2, ![φ.hom ((0 : R), (1 : R)), φ.hom ((1 : R), (0 : R))], ?_, fun k ↦ ?_⟩
  · rw [Ideal.eq_top_iff_one, ← hsum, add_comm]
    exact add_mem (Ideal.subset_span ⟨0, rfl⟩) (Ideal.subset_span ⟨1, rfl⟩)
  -- Over `B[1/e]` the complementary idempotent `e'` with `e e' = 0` becomes `0`.
  have kill (e e' : B) (hm : e * e' = 0) :
      principalLocalizationMap B e e' = 0 := by
    rw [principalLocalizationMap_apply]
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away e) e
    rw [← hu.mul_right_eq_zero, ← map_mul, hm, map_zero]
  fin_cases k
  · refine ⟨false, ?_⟩
    rw [yoneda_obj_map_op_op, mem_idempotentComponent_iff]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact kill _ _ (by rw [mul_comm]; exact hmul)
  · refine ⟨true, ?_⟩
    rw [yoneda_obj_map_op_op, mem_idempotentComponent_iff]
    simp only [↓reduceIte]
    exact kill _ _ hmul

end Idempotent

end TauCeti.FunctorOfPoints
