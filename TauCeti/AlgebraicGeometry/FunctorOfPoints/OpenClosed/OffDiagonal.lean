/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.ResidueField
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Separated
public import TauCeti.CategoryTheory.Subfunctor.Basic
import TauCeti.CategoryTheory.Yoneda

/-!
# The diagonal and off-diagonal subfunctors of a functor of points

Let `F : (CommAlgCat R)ᵒᵖᵒᵖ ⥤ Type u` be a presheaf on the algebraic affine site over a
commutative ring `R`. On the product presheaf `F ⊗ F`, the diagonal subfunctor is
`CategoryTheory.Subfunctor.graph (𝟙 F)`, while the *off-diagonal subfunctor*
`TauCeti.FunctorOfPoints.offDiagonalSubfunctor F` consists of pairs `(x, y)` whose images in every
field-valued `R`-algebra are distinct (the open complement of the diagonal when `F` is separated).

When `F` is separated (`CategoryTheory.Functor.IsSeparated`), the graph `Subfunctor.graph q` of
any morphism `q : L ⟶ F` — in particular the diagonal `Subfunctor.graph (𝟙 F)` — is closed
(`TauCeti.FunctorOfPoints.isClosedSubfunctor_graph`), the off-diagonal subfunctor is open
(`TauCeti.FunctorOfPoints.isOpenSubfunctor_offDiagonalSubfunctor`), and membership in
`offDiagonalSubfunctor F` is detected on prime residue fields
(`TauCeti.FunctorOfPoints.mem_offDiagonalSubfunctor_iff_forall_map_toPrimeResidueField_ne`) and
coincides with `x ≠ y` at field-valued points
(`TauCeti.FunctorOfPoints.mem_offDiagonalSubfunctor_iff_ne_of_isField`). For a representable
functor `yoneda.obj (op S)`, `(f, g)` lies in `offDiagonalSubfunctor` iff the differences
`f(s) - g(s)` generate the unit ideal
(`TauCeti.FunctorOfPoints.mem_offDiagonalSubfunctor_yoneda_iff`).

## Main definitions

* `TauCeti.FunctorOfPoints.offDiagonalSubfunctor`: the subfunctor of `F ⊗ F` consisting of pairs
  whose images in every field-valued `R`-algebra are distinct.

## Main results

* `TauCeti.FunctorOfPoints.isClosedSubfunctor_graph`: the graph `Subfunctor.graph q` of any
  morphism `q : L ⟶ F` into a separated functor is closed (in particular, the diagonal for
  `q = 𝟙 F`).
* `TauCeti.FunctorOfPoints.mem_offDiagonalSubfunctor_iff_eq_top`: general ideal criterion for
  membership in `offDiagonalSubfunctor F`.
* `TauCeti.FunctorOfPoints.isOpenSubfunctor_offDiagonalSubfunctor`: the off-diagonal of a
  separated functor is open.
* `TauCeti.FunctorOfPoints.mem_offDiagonalSubfunctor_iff_forall_map_toPrimeResidueField_ne`: for a
  separated functor, membership in `offDiagonalSubfunctor F` is detected on prime residue fields.
* `TauCeti.FunctorOfPoints.mem_offDiagonalSubfunctor_yoneda_iff`: on `h_S`, `(f, g)` lies in
  `offDiagonalSubfunctor` iff the differences `f(s) - g(s)` generate the unit ideal.

## Provenance

Adapted from `New.Variety.offDiagonal` in `grh/src/Lib/General/Geometry/EtaleCharts.lean` of
`lsernau/grh-lean` at commit `72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026
Anthropic, PBC), generalized from functors over a field `k` to presheaves on `(CommAlgCat R)ᵒᵖ`
over an arbitrary commutative ring `R`.
-/

public section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite

universe u

namespace TauCeti.FunctorOfPoints

open _root_.CommAlgCat

variable {R : Type u} [CommRing R]

/-- For a separated functor `F`, the morphisms `φ : A ⟶ B` equalizing two points `x` and `y` of
`F` over `A` are those whose kernel contains a fixed ideal `J` of `A`: `IsSeparated` read on the
affine site. -/
private lemma exists_ideal_map_eq_map_iff {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}
    (hF : (opOp (CommAlgCat.{u} R) ⋙ F).IsSeparated (forget₂ (CommAlgCat.{u} R) CommRingCat))
    {A : CommAlgCat.{u} R} (x y : F.obj (op (op A))) :
    ∃ J : Ideal A, ∀ ⦃B : CommAlgCat.{u} R⦄ (φ : A ⟶ B),
      F.map φ.op.op x = F.map φ.op.op y ↔ J ≤ RingHom.ker (φ.hom : A →+* B) := by
  obtain ⟨J, hJ⟩ := (CategoryTheory.Functor.isSeparated_iff.1 hF) x y
  simp only [Functor.comp_map, opOp_map, CommAlgCat.forget₂_commRingCat_map,
    CommRingCat.hom_ofHom] at hJ
  exact ⟨J, hJ⟩

/-! ### Closedness of the graph -/

/-- The graph subfunctor `Subfunctor.graph q` of any morphism `q : L ⟶ F` into a separated functor
`F` is closed (in particular, taking `q = 𝟙 F`, the diagonal `Subfunctor.graph (𝟙 F)` is closed).
-/
theorem isClosedSubfunctor_graph {F L : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}
    (hF : (opOp (CommAlgCat.{u} R) ⋙ F).IsSeparated (forget₂ (CommAlgCat.{u} R) CommRingCat))
    (q : L ⟶ F) :
    IsClosedSubfunctor (Subfunctor.graph q) := by
  rw [isClosedSubfunctor_iff]
  intro A p
  obtain ⟨J, hJ⟩ := exists_ideal_map_eq_map_iff hF (q.app (op (op A)) p.2) p.1
  refine ⟨J, fun B φ ↦ ?_⟩
  rw [Monoidal.tensorObj_map, tensor_apply, Subfunctor.mem_graph_obj]
  dsimp only
  rw [NatTrans.naturality_apply q, hJ φ]
  simp [le_iff_mem_imp_mem]

/-! ### The off-diagonal subfunctor -/

/-- The off-diagonal subfunctor of `F ⊗ F`, consisting of pairs `(x, y)` whose images in every
field-valued `R`-algebra are distinct (the open complement of the diagonal when `F` is separated).
-/
def offDiagonalSubfunctor (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) : Subfunctor (F ⊗ F) where
  obj A := {p | ∀ (L : CommAlgCat.{u} R), IsField L → ∀ (φ : A.unop.unop ⟶ L),
    F.map φ.op.op p.1 ≠ F.map φ.op.op p.2}
  map f p hp L hL φ := by
    rw [Monoidal.tensorObj_map, tensor_apply]
    simpa [op_comp, Functor.map_comp] using hp L hL (f.unop.unop ≫ φ)

/-- Unfolds membership in `offDiagonalSubfunctor F`. -/
@[simp]
theorem mem_offDiagonalSubfunctor_iff {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}
    {A : CommAlgCat.{u} R} {p : (F ⊗ F).obj (op (op A))} :
    p ∈ (offDiagonalSubfunctor F).obj (op (op A)) ↔
      ∀ (L : CommAlgCat.{u} R), IsField L → ∀ (φ : A ⟶ L),
        F.map φ.op.op p.1 ≠ F.map φ.op.op p.2 :=
  Iff.rfl

/-- The preimage of `offDiagonalSubfunctor G` along `f ⊗ₘ f` is contained in
`offDiagonalSubfunctor F`. -/
theorem preimage_tensorHom_offDiagonalSubfunctor_le {F G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}
    (f : F ⟶ G) :
    (offDiagonalSubfunctor G).preimage (f ⊗ₘ f) ≤ offDiagonalSubfunctor F := by
  intro A p hp L hL φ heq
  apply hp L hL φ
  rw [Monoidal.tensorHom_app, tensor_apply]
  simpa only [NatTrans.naturality_apply] using congrArg (f.app (op (op L))) heq

/-- The preimage of `offDiagonalSubfunctor G` along `f ⊗ₘ f` for a monomorphism `f` is
`offDiagonalSubfunctor F`. -/
@[simp]
theorem preimage_tensorHom_offDiagonalSubfunctor {F G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}
    (f : F ⟶ G) [Mono f] :
    (offDiagonalSubfunctor G).preimage (f ⊗ₘ f) = offDiagonalSubfunctor F := by
  refine le_antisymm (preimage_tensorHom_offDiagonalSubfunctor_le f) fun A p hp L hL φ heq ↦ ?_
  apply hp L hL φ
  rw [Monoidal.tensorHom_app, tensor_apply] at heq
  have hnat1 := NatTrans.naturality_apply f φ.op.op p.1
  have hnat2 := NatTrans.naturality_apply f φ.op.op p.2
  exact ((mono_iff_injective (f.app (op (op L)))).1 inferInstance)
    (hnat1.trans (heq.trans hnat2.symm))

/-- At a field-valued point, membership in `offDiagonalSubfunctor F` implies the two coordinates
are distinct. -/
theorem ne_of_mem_offDiagonalSubfunctor_of_isField {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}
    {K : CommAlgCat.{u} R} (hK : IsField K) {p : (F ⊗ F).obj (op (op K))}
    (hp : p ∈ (offDiagonalSubfunctor F).obj (op (op K))) : p.1 ≠ p.2 := by
  simpa using hp K hK (𝟙 K)

/-- **Ideal criterion for the off-diagonal.** If an ideal `J` of `A` classifies morphisms
`f : A ⟶ B` equating `p.1` and `p.2`, then `p` lies in `offDiagonalSubfunctor F` iff `J = ⊤`. -/
theorem mem_offDiagonalSubfunctor_iff_eq_top {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}
    {A : CommAlgCat.{u} R} {p : (F ⊗ F).obj (op (op A))} {J : Ideal A}
    (hJ : ∀ ⦃B : CommAlgCat.{u} R⦄ (f : A ⟶ B),
      F.map f.op.op p.1 = F.map f.op.op p.2 ↔ J ≤ RingHom.ker (f.hom : A →+* B)) :
    p ∈ (offDiagonalSubfunctor F).obj (op (op A)) ↔ J = ⊤ := by
  refine ⟨fun hmem ↦ ?_, fun htop L hL φ heq ↦ ?_⟩
  · by_contra hne
    obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hne
    let q : PrimeSpectrum A := ⟨m, hm.isPrime⟩
    have hker : J ≤ RingHom.ker ((toPrimeResidueField q).hom : A →+* q.asIdeal.ResidueField) := by
      rw [CommAlgCat.hom_ofHom, IsScalarTower.coe_toAlgHom, Ideal.ker_algebraMap_residueField]
      exact hJm
    exact hmem (primeResidueField q) (Field.toIsField _) (toPrimeResidueField q)
      ((hJ (toPrimeResidueField q)).2 hker)
  · let : Field L := hL.toField
    exact RingHom.ker_ne_top (φ.hom : A →+* L) (top_le_iff.1 (htop ▸ (hJ φ).1 heq))

/-- The intersection of `Subfunctor.graph (𝟙 F)` and `offDiagonalSubfunctor F` is supported over
the zero ring. -/
theorem subsingleton_of_mem_graph_id_inf_offDiagonalSubfunctor
    {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} {A : CommAlgCat.{u} R} {p : (F ⊗ F).obj (op (op A))}
    (hp : p ∈ (Subfunctor.graph (𝟙 F) ⊓ offDiagonalSubfunctor F).obj (op (op A))) :
    Subsingleton A := by
  have hpeq : p.1 = p.2 := ((Subfunctor.mem_graph_obj (𝟙 F) p).1 hp.1).symm
  have htop : (⊥ : Ideal A) = ⊤ := (mem_offDiagonalSubfunctor_iff_eq_top (J := ⊥)
    fun _ _ ↦ by simp [hpeq]).1 hp.2
  exact subsingleton_iff_zero_eq_one.1 (Ideal.mem_bot.1 ((Ideal.eq_top_iff_one _).1 htop)).symm

/-- The off-diagonal subfunctor of a separated functor is open. -/
theorem isOpenSubfunctor_offDiagonalSubfunctor {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}
    (hF : (opOp (CommAlgCat.{u} R) ⋙ F).IsSeparated (forget₂ (CommAlgCat.{u} R) CommRingCat)) :
    IsOpenSubfunctor (offDiagonalSubfunctor F) := by
  rw [isOpenSubfunctor_iff]
  intro A p
  obtain ⟨J, hJ⟩ := exists_ideal_map_eq_map_iff hF p.1 p.2
  refine ⟨J, fun B φ ↦ ?_⟩
  refine mem_offDiagonalSubfunctor_iff_eq_top fun C ψ ↦ ?_
  rw [Monoidal.tensorObj_map, tensor_apply]
  simpa [Ideal.map_le_iff_le_comap, RingHom.comap_ker, AlgHom.comp_toRingHom] using hJ (φ ≫ ψ)

/-- For a separated functor, a field-valued pair lies in `offDiagonalSubfunctor F` iff its two
coordinates are distinct. -/
theorem mem_offDiagonalSubfunctor_iff_ne_of_isField {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}
    (hF : (opOp (CommAlgCat.{u} R) ⋙ F).IsSeparated (forget₂ (CommAlgCat.{u} R) CommRingCat))
    {K : CommAlgCat.{u} R} (hK : IsField K) {p : (F ⊗ F).obj (op (op K))} :
    p ∈ (offDiagonalSubfunctor F).obj (op (op K)) ↔ p.1 ≠ p.2 := by
  let : Field K := hK.toField
  obtain ⟨J, hJ⟩ := exists_ideal_map_eq_map_iff hF p.1 p.2
  rw [mem_offDiagonalSubfunctor_iff_eq_top hJ]
  -- `p.1 = p.2` iff `J ≤ ker (𝟙 K) = ⊥`, and an ideal of a field is `⊤` iff it is not `⊥`
  have hker : RingHom.ker ((𝟙 K : K ⟶ K).hom : K →+* K) = ⊥ := by
    ext
    simp [RingHom.mem_ker]
  have hpJ : p.1 = p.2 ↔ J = ⊥ := by
    rw [← le_bot_iff, ← hker, ← hJ (𝟙 K)]
    simp
  rw [Ne, hpJ]
  rcases Ideal.eq_bot_or_top J with h | h <;> simp [h]

/-- For a separated functor, membership in `offDiagonalSubfunctor F` is detected on prime residue
fields. -/
theorem mem_offDiagonalSubfunctor_iff_forall_map_toPrimeResidueField_ne
    {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}
    (hF : (opOp (CommAlgCat.{u} R) ⋙ F).IsSeparated (forget₂ (CommAlgCat.{u} R) CommRingCat))
    {A : CommAlgCat.{u} R} {p : (F ⊗ F).obj (op (op A))} :
    p ∈ (offDiagonalSubfunctor F).obj (op (op A)) ↔
      ∀ q : PrimeSpectrum A,
        F.map (toPrimeResidueField q).op.op p.1 ≠ F.map (toPrimeResidueField q).op.op p.2 := by
  rw [mem_iff_forall_map_toPrimeResidueField_mem (isOpenSubfunctor_offDiagonalSubfunctor hF)]
  refine forall_congr' fun q ↦ ?_
  rw [mem_offDiagonalSubfunctor_iff_ne_of_isField hF (Field.toIsField q.asIdeal.ResidueField),
    Monoidal.tensorObj_map, tensor_apply]

/-- On a representable functor `h_S`, a pair of maps `(f, g) : S ⟶ A` lies in
`offDiagonalSubfunctor` iff the differences `f(s) - g(s)` generate the unit ideal of `A`. -/
theorem mem_offDiagonalSubfunctor_yoneda_iff {S A : CommAlgCat.{u} R}
    {p : (yoneda.obj (op S) ⊗ yoneda.obj (op S)).obj (op (op A))} :
    p ∈ (offDiagonalSubfunctor (yoneda.obj (op S))).obj (op (op A)) ↔
      Ideal.span (Set.range fun s : S ↦ p.1.unop.hom s - p.2.unop.hom s) = ⊤ := by
  refine mem_offDiagonalSubfunctor_iff_eq_top fun B φ ↦ ?_
  have h := (Functor.CorepresentableBy.opOpCompYonedaObj S).map_eq_map_iff_span_le
    (ι := forget₂ (CommAlgCat.{u} R) CommRingCat) φ p.1 p.2
  simpa [Functor.CorepresentableBy.opOpCompYonedaObj_homEquiv] using h

end TauCeti.FunctorOfPoints
