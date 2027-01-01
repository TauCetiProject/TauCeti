/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.LocallyCorepresentable
import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Composition
import TauCeti.CategoryTheory.Subfunctor.Image

/-!
# Perfect schemes fibred over a perfect scheme

Let `π : F ⟶ G` be a map of functors on the perfect `R`-algebras of characteristic `p`. For a point
`g ∈ G(S)`, the fibre of `π` over `g` is the functor on perfect `S`-algebras which takes `T` to the
points of `F(T)` lying over the extension of `g` to `T`. If `G` is a perfect scheme and so are all
these fibres, then `F` is a perfect scheme
(`TauCeti.FunctorOfPoints.Perfect.IsLocallyCorepresentable.of_isFiber`). An open chart of `G` over
`S` and an open chart of the fibre over it, corepresented by a perfect `S`-algebra `E`, give an open
chart of `F` corepresented by `E` as an `R`-algebra.

## Main definitions

* `TauCeti.FunctorOfPoints.Perfect.IsFiber π g j`: the map `j : H ⟶ F` identifies `H` with the fibre
  of `π` over `g`.
* `TauCeti.FunctorOfPoints.Perfect.fiber π g`: the fibre of `π` over `g`, as a subfunctor of the
  restriction of `F` to perfect `S`-algebras.
* `TauCeti.FunctorOfPoints.Perfect.pointHom x`: the map from the one-point functor on perfect
  `S`-algebras given by a point `x` of `F` over `S`.

## Main results

* `TauCeti.FunctorOfPoints.Perfect.IsFiber.iso_comp`,
  `TauCeti.FunctorOfPoints.Perfect.IsFiber.comp_iso`: fibres are preserved by isomorphisms of the
  fibre and of the base.
* `TauCeti.FunctorOfPoints.Perfect.IsFiber.comp_mono_iff`: fibres do not change when the base is
  embedded in a larger functor.
* `TauCeti.FunctorOfPoints.Perfect.IsFiber.comp_isPullback`: the fibres of a base change of `π` are
  fibres of `π`.
* `TauCeti.FunctorOfPoints.Perfect.IsFiber.iso_hom_comp`: the isomorphism
  `TauCeti.FunctorOfPoints.Perfect.IsFiber.iso` between two functors which are identified with the
  fibre over `g` is compatible with their maps to `F`.
* `TauCeti.FunctorOfPoints.Perfect.IsFiber.exists_isFiber_fromPreimage`: a fibre of `π` is a fibre
  of its restriction to the preimage of a subfunctor.
* `TauCeti.FunctorOfPoints.Perfect.IsFiber.exists_app_eq`: a point of `F(A)` over the extension of
  `g` along `θ : S ⟶ A` comes from the fibre over `g`.
* `TauCeti.FunctorOfPoints.Perfect.IsFiber.exists_map_eq_of_map_app_eq`: points of the fibre with
  the same image in `F(A)` agree in the fibre, over `A` as a perfect `S`-algebra.
* `TauCeti.FunctorOfPoints.Perfect.IsFiber.exists_map_eq`: a point of the fibre over `T'` comes from
  `T ⟶ T'` if its image in `F` does and `G` takes `T ⟶ T'` to an injective map.
* `TauCeti.FunctorOfPoints.Perfect.IsFiber.isOpenChart`: open charts of the fibre over an open chart
  are open charts of the total space.
* `TauCeti.FunctorOfPoints.Perfect.isSheaf_of_isFiber`: a functor over a sheaf whose fibres are
  sheaves is a sheaf.
* `TauCeti.FunctorOfPoints.Perfect.IsLocallyCorepresentable.of_isFiber`: a functor over a perfect
  scheme whose fibres are perfect schemes is a perfect scheme.

## References

* M. Demazure, P. Gabriel, *Groupes algébriques I*, I.1.3.
* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), §7.
-/

public section

open CategoryTheory Opposite CommAlgCat TauCeti.CommAlgCat

universe v w u

namespace TauCeti.FunctorOfPoints.Perfect

variable {p : ℕ} {R : Type u} [CommRing R]

/-! ### The map given by a point -/

/-- The map from the one-point functor on perfect `S`-algebras to the restriction of `F` given by a
point `x` of `F` over `S`. Its value over `T` is the extension of `x` along `S → T`. -/
noncomputable def pointHom {F : PerfectFpAlgCat.{w} p R ⥤ Type v} {S : PerfectFpAlgCat.{w} p R}
    (x : F.obj S) :
    (Functor.const _).obj PUnit.{v + 1} ⟶ perfectRestrictScalars (algebraMap R S.obj) ⋙ F where
  app T := ↾fun _ ↦ F.map (perfectStructureMap T) x
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun _ ↦
    (congrArg (fun φ ↦ F.map φ x) (perfectStructureMap_comp_map f).symm).trans
      (Functor.map_comp_apply _ _ _ _)

/-- The value of `TauCeti.FunctorOfPoints.Perfect.pointHom x` is the extension of `x`. -/
@[simp↓]
theorem pointHom_app_apply {F : PerfectFpAlgCat.{w} p R ⥤ Type v} {S : PerfectFpAlgCat.{w} p R}
    (x : F.obj S) (T : PerfectFpAlgCat.{w} p S.obj) (a : PUnit) :
    (pointHom x).app T a = F.map (perfectStructureMap T) x :=
  (rfl)

/-! ### Fibres of maps of functors -/

section Fiber

variable {F G : PerfectFpAlgCat.{w} p R ⥤ Type v}

/-- A functor `H` on perfect `S`-algebras, with a natural map `j` from `H` to the restriction of
`F`, is the *fibre* of `π : F ⟶ G` over a point `g ∈ G(S)` when `j` identifies `H(T)`, for every
perfect `S`-algebra `T`, with the points of `F(T)` which `π` sends to the extension of `g` along
`S → T`. -/
structure IsFiber (π : F ⟶ G) {S : PerfectFpAlgCat.{w} p R} (g : G.obj S)
    {H : PerfectFpAlgCat.{w} p S.obj ⥤ Type v}
    (j : H ⟶ perfectRestrictScalars (algebraMap R S.obj) ⋙ F) : Prop where
  injective (T : PerfectFpAlgCat.{w} p S.obj) : Function.Injective (j.app T)
  mem_range_iff {T : PerfectFpAlgCat.{w} p S.obj}
    {y : F.obj ((perfectRestrictScalars (algebraMap R S.obj)).obj T)} :
    y ∈ Set.range (j.app T) ↔ π.app _ y = G.map (perfectStructureMap T) g

variable {π : F ⟶ G}

namespace IsFiber

variable {S : PerfectFpAlgCat.{w} p R} {g : G.obj S} {H : PerfectFpAlgCat.{w} p S.obj ⥤ Type v}
  {j : H ⟶ perfectRestrictScalars (algebraMap R S.obj) ⋙ F}

/-- Points of the fibre over `g` map to the extensions of `g`. -/
theorem app_app (hj : IsFiber π g j) {T : PerfectFpAlgCat.{w} p S.obj} (z : H.obj T) :
    π.app _ (j.app T z) = G.map (perfectStructureMap T) g :=
  hj.mem_range_iff.1 ⟨z, rfl⟩

/-- A functor isomorphic to the fibre over `g` is the fibre over `g`. -/
theorem iso_comp (hj : IsFiber π g j) {H' : PerfectFpAlgCat.{w} p S.obj ⥤ Type v} (e : H' ≅ H) :
    IsFiber π g (e.hom ≫ j) where
  injective T := by
    rw [NatTrans.comp_app, ConcreteCategory.coe_comp]
    exact (hj.injective T).comp (ConcreteCategory.bijective_of_isIso (e.hom.app T)).1
  mem_range_iff := by
    intro T y
    rw [NatTrans.comp_app, ConcreteCategory.coe_comp,
      (ConcreteCategory.bijective_of_isIso (e.hom.app T)).2.range_comp, hj.mem_range_iff]

/-- A monomorphism `i : G ⟶ G'` identifies the fibre of `π : F ⟶ G` over a point `g` with the fibre
of `π ≫ i` over the image of `g`. -/
theorem comp_mono_iff {G' : PerfectFpAlgCat.{w} p R ⥤ Type v} (i : G ⟶ G') [Mono i] :
    IsFiber (π ≫ i) (i.app S g) j ↔ IsFiber π g j := by
  have key {T : PerfectFpAlgCat.{w} p S.obj}
      (y : F.obj ((perfectRestrictScalars (algebraMap R S.obj)).obj T)) :
      (π ≫ i).app _ y = G'.map (perfectStructureMap T) (i.app S g) ↔
        π.app _ y = G.map (perfectStructureMap T) g := by
    rw [NatTrans.comp_app_apply, ← NatTrans.naturality_apply,
      ((mono_iff_injective (i.app _)).1 inferInstance).eq_iff]
  exact ⟨fun hj ↦ ⟨hj.injective, hj.mem_range_iff.trans (key _)⟩,
    fun hj ↦ ⟨hj.injective, hj.mem_range_iff.trans (key _).symm⟩⟩

/-- An isomorphism `e : G ≅ G'` identifies the fibre of `π : F ⟶ G` over a point `g` with the fibre
of `π ≫ e.hom` over the image of `g`. -/
theorem comp_iso (hj : IsFiber π g j) {G' : PerfectFpAlgCat.{w} p R ⥤ Type v} (e : G ≅ G') :
    IsFiber (π ≫ e.hom) (e.hom.app S g) j :=
  (comp_mono_iff e.hom).2 hj

/-- **Fibres of a base change.** If `π : F ⟶ G` is the base change of `π₀ : F₀ ⟶ G₀` along
`b : G ⟶ G₀`, then the fibre of `π` over a point `g` is the fibre of `π₀` over the image of `g`. -/
theorem comp_isPullback (hj : IsFiber π g j) {F₀ G₀ : PerfectFpAlgCat.{w} p R ⥤ Type v}
    {π₀ : F₀ ⟶ G₀} {a : F ⟶ F₀} {b : G ⟶ G₀} (h : IsPullback a π π₀ b) :
    IsFiber π₀ (b.app S g) (j ≫ Functor.whiskerLeft _ a) where
  injective T z z' hz := hj.injective T <| Limits.Types.ext_of_isPullback (h.app _)
    (by simpa using hz) (by rw [hj.app_app, hj.app_app])
  mem_range_iff {T y} := by
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨z, rfl⟩
      rw [← NatTrans.naturality_apply, ← hj.app_app z]
      simpa using congr($(h.w).app _ (j.app T z))
    · obtain ⟨z, hz, hz'⟩ := Limits.Types.exists_of_isPullback (h.app _) y
        (G.map (perfectStructureMap T) g) (hy.trans (NatTrans.naturality_apply ..).symm)
      obtain ⟨w, rfl⟩ := hj.mem_range_iff.2 hz'
      exact ⟨w, hz⟩

/-- The map which identifies a functor with the fibre over `g` is a monomorphism. -/
theorem mono (hj : IsFiber π g j) : Mono j :=
  (NatTrans.mono_iff_mono_app j).2 fun T ↦ (mono_iff_injective _).2 (hj.injective T)

section Iso

variable (hj : IsFiber π g j) {H' : PerfectFpAlgCat.{w} p S.obj ⥤ Type v}
  {j' : H' ⟶ perfectRestrictScalars (algebraMap R S.obj) ⋙ F} (hj' : IsFiber π g j')

include hj hj' in
/-- Any two functors which are identified with the fibre over `g` have the same image in `F`. -/
theorem range_eq : Subfunctor.range j = Subfunctor.range j' :=
  Subfunctor.ext <| funext fun _ ↦ Set.ext fun _ ↦ hj.mem_range_iff.trans hj'.mem_range_iff.symm

/-- **Uniqueness of the fibre.** The isomorphism between any two functors which are identified with
the fibre over `g`. It is compatible with their maps to `F`. -/
noncomputable def iso : H ≅ H' :=
  haveI := hj.mono
  haveI := hj'.mono
  Subfunctor.isoOfRangeEq j (hj.range_eq hj') ≪≫ (Subfunctor.isoOfRangeEq j' rfl).symm

/-- The isomorphism between two forms of the fibre is compatible with the maps to `F`. -/
@[reassoc (attr := simp)]
theorem iso_hom_comp : (hj.iso hj').hom ≫ j' = j := by
  have := hj.mono
  have := hj'.mono
  exact (Category.assoc ..).trans <| (congrArg (_ ≫ ·) <| (Iso.inv_comp_eq _).2
    (Subfunctor.isoOfRangeEq_hom_ι j' rfl).symm).trans (Subfunctor.isoOfRangeEq_hom_ι j _)

/-- The inverse of the isomorphism between two forms of the fibre is compatible with the maps to
`F`. -/
@[reassoc (attr := simp)]
theorem iso_inv_comp : (hj.iso hj').inv ≫ j = j' :=
  (Iso.inv_comp_eq _).2 (hj.iso_hom_comp hj').symm

end Iso

/-- For a point `z` of the fibre over `g` and a map `ψ : T ⟶ A` of perfect `R`-algebras, `π` sends
the image of `z` in `F(A)` to the extension of `g` along `S → T → A`. -/
theorem app_map_app (hj : IsFiber π g j) {T : PerfectFpAlgCat.{w} p S.obj} (z : H.obj T)
    {A : PerfectFpAlgCat.{w} p R}
    (ψ : (perfectRestrictScalars (algebraMap R S.obj)).obj T ⟶ A) :
    π.app A (F.map ψ (j.app T z)) = G.map (perfectStructureMap T ≫ ψ) g := by
  rw [NatTrans.naturality_apply, hj.app_app, ← Functor.map_comp_apply]

/-- A point `y ∈ F(A)` whose image in `G` is the extension of `g` along `θ : S ⟶ A` comes from a
point of the fibre over `g`, when `A` is read as a perfect `S`-algebra through `θ`. -/
theorem exists_app_eq (hj : IsFiber π g j) {A : PerfectFpAlgCat.{w} p R} {y : F.obj A}
    {θ : S ⟶ A} (hy : π.app A y = G.map θ g) :
    ∃ (T : PerfectFpAlgCat.{w} p S.obj)
      (e : A ≅ (perfectRestrictScalars (algebraMap R S.obj)).obj T) (z : H.obj T),
      θ ≫ e.hom = perfectStructureMap T ∧ j.app T z = F.map e.hom y := by
  obtain ⟨T, e, he⟩ := exists_iso_perfectRestrictScalars_obj θ
  obtain ⟨z, hz⟩ := (hj.mem_range_iff (y := F.map e.hom y)).2 (by
    rw [NatTrans.naturality_apply, hy, ← Functor.map_comp_apply, he])
  exact ⟨T, e, z, he, hz⟩

/-- Let `z` and `z'` be points of the fibre over `g`, with values in `E` and `E'`, whose images in
`F(A)` along `φ` and `ψ` agree. If maps out of `S` are determined by their values at `g`, then `φ`
and `ψ` are maps of perfect `S`-algebras for one `S`-algebra structure on `A`, and `z` and `z'` have
the same image in the points of the fibre over this algebra. -/
theorem exists_map_eq_of_map_app_eq (hj : IsFiber π g j)
    (hg : ∀ {B : PerfectFpAlgCat.{w} p R} {θ θ' : S ⟶ B}, G.map θ g = G.map θ' g → θ = θ')
    {E E' : PerfectFpAlgCat.{w} p S.obj} {z : H.obj E} {z' : H.obj E'}
    {A : PerfectFpAlgCat.{w} p R}
    {φ : (perfectRestrictScalars (algebraMap R S.obj)).obj E ⟶ A}
    {ψ : (perfectRestrictScalars (algebraMap R S.obj)).obj E' ⟶ A}
    (h : F.map φ (j.app E z) = F.map ψ (j.app E' z')) :
    ∃ (T : PerfectFpAlgCat.{w} p S.obj)
      (e : A ≅ (perfectRestrictScalars (algebraMap R S.obj)).obj T) (φ' : E ⟶ T) (ψ' : E' ⟶ T),
      (perfectRestrictScalars (algebraMap R S.obj)).map φ' = φ ≫ e.hom ∧
        (perfectRestrictScalars (algebraMap R S.obj)).map ψ' = ψ ≫ e.hom ∧
          H.map φ' z = H.map ψ' z' := by
  have hθ : perfectStructureMap E ≫ φ = perfectStructureMap E' ≫ ψ :=
    hg <| (hj.app_map_app z φ).symm.trans <| (congrArg _ h).trans (hj.app_map_app z' ψ)
  obtain ⟨T, e, he⟩ := exists_iso_perfectRestrictScalars_obj (perfectStructureMap E ≫ φ)
  obtain ⟨φ', hφ'⟩ := exists_perfectRestrictScalars_map_eq (φ ≫ e.hom)
    ((Category.assoc _ _ _).symm.trans he)
  obtain ⟨ψ', hψ'⟩ := exists_perfectRestrictScalars_map_eq (ψ ≫ e.hom)
    ((Category.assoc _ _ _).symm.trans (hθ ▸ he))
  refine ⟨T, e, φ', ψ', hφ', hψ', hj.injective T ?_⟩
  simp only [NatTrans.naturality_apply, Functor.comp_map, hφ', hψ', Functor.map_comp_apply, h]

/-- Let `ι : T ⟶ T'` be a map of perfect `S`-algebras which `G` takes to an injective map. A point
of the fibre over `T'` comes from the fibre over `T` if its image in `F(T')` comes from `F(T)`. -/
theorem exists_map_eq (hj : IsFiber π g j) {T T' : PerfectFpAlgCat.{w} p S.obj} (ι : T ⟶ T')
    (hι : Function.Injective (G.map ((perfectRestrictScalars (algebraMap R S.obj)).map ι)))
    {y : F.obj ((perfectRestrictScalars (algebraMap R S.obj)).obj T)} {z : H.obj T'}
    (h : F.map ((perfectRestrictScalars (algebraMap R S.obj)).map ι) y = j.app T' z) :
    ∃ z₀ : H.obj T, H.map ι z₀ = z := by
  obtain ⟨z₀, hz₀⟩ := hj.mem_range_iff.2 <| hι (a₁ := π.app _ y) (by
    rw [← NatTrans.naturality_apply, h, hj.app_app, ← Functor.map_comp_apply,
      perfectStructureMap_comp_map])
  exact ⟨z₀, hj.injective T' (by rw [NatTrans.naturality_apply, hz₀, Functor.comp_map, h])⟩

end IsFiber

variable (π) in
/-- **The fibre of `π : F ⟶ G` over a point `g ∈ G(S)`**, as a subfunctor of the restriction of `F`
to perfect `S`-algebras: the points which `π` sends to the extension of `g`. -/
def fiber {S : PerfectFpAlgCat.{w} p R} (g : G.obj S) :
    Subfunctor (perfectRestrictScalars (algebraMap R S.obj) ⋙ F) where
  obj T := {y | π.app _ y = G.map (perfectStructureMap T) g}
  map {T T'} φ y hy := by
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Functor.comp_map, NatTrans.naturality_apply, hy,
      ← Functor.map_comp_apply, perfectStructureMap_comp_map]

/-- A point of `F` over a perfect `S`-algebra lies in the fibre over `g` exactly when `π` sends it
to the extension of `g`. -/
@[simp↓]
theorem mem_fiber {S : PerfectFpAlgCat.{w} p R} {g : G.obj S} {T : PerfectFpAlgCat.{w} p S.obj}
    {y : F.obj ((perfectRestrictScalars (algebraMap R S.obj)).obj T)} :
    y ∈ (fiber π g).obj T ↔ π.app _ y = G.map (perfectStructureMap T) g :=
  Iff.rfl

variable (π) in
/-- The subfunctor `TauCeti.FunctorOfPoints.Perfect.fiber π g` is the fibre of `π` over `g`. -/
theorem isFiber_fiber_ι {S : PerfectFpAlgCat.{w} p R} (g : G.obj S) :
    IsFiber π g (fiber π g).ι where
  injective _ := Subtype.val_injective
  mem_range_iff := by
    intro T y
    exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.property, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩

/-- **The fibres of a map over a subfunctor.** Let `Y` be a subfunctor of `G` and `g ∈ Y(S)`. The
fibre of `π : F ⟶ G` over `g` is also the fibre over `g` of the restriction of `π` to the preimage
of `Y`. -/
theorem IsFiber.exists_isFiber_fromPreimage {Y : Subfunctor G} {S : PerfectFpAlgCat.{w} p R}
    {g : Y.toFunctor.obj S} {H : PerfectFpAlgCat.{w} p S.obj ⥤ Type v}
    {j : H ⟶ perfectRestrictScalars (algebraMap R S.obj) ⋙ F} (hj : IsFiber π g.val j) :
    ∃ j' : H ⟶ perfectRestrictScalars (algebraMap R S.obj) ⋙ (Y.preimage π).toFunctor,
      IsFiber (Y.fromPreimage π) g j' := by
  have hmem (T) (z : H.obj T) : π.app _ (j.app T z) ∈ Y.obj _ := by
    rw [hj.app_app]
    exact Y.map _ g.property
  refine ⟨{ app T := ↾fun z ↦ ⟨j.app T z, hmem T z⟩
            naturality T T' φ := ConcreteCategory.hom_ext _ _ fun z ↦
              Subtype.ext (NatTrans.naturality_apply j φ z) }, fun T z z' h ↦ ?_, ?_⟩
  · exact hj.injective T (congrArg Subtype.val h)
  · intro T y
    refine Iff.trans ?_ ((hj.mem_range_iff (y := y.val)).trans
      ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩)
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, congrArg Subtype.val hz⟩, fun ⟨z, hz⟩ ↦ ⟨z, Subtype.ext hz⟩⟩

end Fiber

/-! ### Charts and sheaves -/

variable {F G : PerfectFpAlgCat.{u} p R ⥤ Type u} {π : F ⟶ G}

namespace IsFiber

variable {S : PerfectFpAlgCat.{u} p R} {g : G.obj S} {H : PerfectFpAlgCat.{u} p S.obj ⥤ Type u}
  {j : H ⟶ perfectRestrictScalars (algebraMap R S.obj) ⋙ F}

/-- An open chart of `G` and an open chart `v` of the fibre over it determine a map
`Hom(E, -) → F` which is injective. -/
private theorem eq_of_map_app_eq (hj : IsFiber π g j) (hg : IsOpenChart g)
    {E : PerfectFpAlgCat.{u} p S.obj} {v : H.obj E} (hv : IsOpenChart v)
    {A : PerfectFpAlgCat.{u} p R}
    {φ ψ : (perfectRestrictScalars (algebraMap R S.obj)).obj E ⟶ A}
    (h : F.map φ (j.app E v) = F.map ψ (j.app E v)) : φ = ψ := by
  obtain ⟨T, e, φ', ψ', hφ', hψ', h'⟩ := hj.exists_map_eq_of_map_app_eq hg.injective h
  rw [← cancel_mono e.hom, ← hφ', ← hψ', hv.injective h']

/-- Let `g` be an open chart of `G` and `v` an open chart of the fibre over `g`. If the image of
`y ∈ F(A)` factors through `g`, then the locus where `y` factors through `v` is open. -/
private theorem exists_ideal_of_app_eq (hj : IsFiber π g j) (hg : IsOpenChart g)
    {E : PerfectFpAlgCat.{u} p S.obj} {v : H.obj E} (hv : IsOpenChart v)
    {A : PerfectFpAlgCat.{u} p R} (y : F.obj A) (θ : S ⟶ A) (hy : π.app A y = G.map θ g) :
    ∃ I : Ideal A.obj, ∀ {B : PerfectFpAlgCat.{u} p R} (φ : A ⟶ B),
      (∃ ψ, F.map ψ (j.app E v) = F.map φ y) ↔ I.map (φ.hom.hom : A.obj →+* B.obj) = ⊤ := by
  obtain ⟨T, e, z, he, hz⟩ := hj.exists_app_eq hy
  obtain ⟨I, hI⟩ := hv.exists_ideal z
  refine ⟨I.map e.inv.hom.hom.toRingHom, fun {B} φ ↦ ?_⟩
  obtain ⟨T', e', he'⟩ := exists_iso_perfectRestrictScalars_obj (θ ≫ φ)
  obtain ⟨χ, hχ⟩ := exists_perfectRestrictScalars_map_eq (T := T) (e.inv ≫ φ ≫ e'.hom) (by
    rw [← he', ← he]; simp)
  have hχz : j.app T' (H.map χ z) = F.map e'.hom (F.map φ y) := by
    rw [NatTrans.naturality_apply, hz, Functor.comp_map, hχ]
    simp only [← Functor.map_comp_apply, Iso.hom_inv_id_assoc]
  have hψ (ψ' : E ⟶ T') : H.map ψ' v = H.map χ z ↔
      F.map ((perfectRestrictScalars (algebraMap R S.obj)).map ψ' ≫ e'.inv) (j.app E v) =
        F.map φ y := by
    rw [← (hj.injective T').eq_iff, hχz, NatTrans.naturality_apply, Functor.comp_map,
      ← (ConcreteCategory.bijective_of_isIso (F.map e'.hom)).injective.eq_iff,
      ← Functor.map_comp_apply F (_ ≫ _) e'.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hideal : I.map (χ.hom.hom : T.obj →+* T'.obj) = ⊤ ↔
      (I.map e.inv.hom.hom.toRingHom).map (φ.hom.hom : A.obj →+* B.obj) = ⊤ := by
    have h₁ : (χ.hom.hom : T.obj →+* T'.obj) = e'.hom.hom.hom.toRingHom.comp
        ((φ.hom.hom : A.obj →+* B.obj).comp e.inv.hom.hom.toRingHom) :=
      congrArg (fun χ ↦ χ.hom.hom.toRingHom) hχ
    rw [h₁, ← Ideal.map_map, ← Ideal.map_map]
    exact Ideal.map_eq_top_of_bijective _
      (algEquivOfIso ((isPerfectFpAlgebra p).ι.mapIso e')).bijective
  rw [← hideal, ← hI]
  constructor
  · rintro ⟨ψ, h⟩
    obtain ⟨ψ', hψ'⟩ := exists_perfectRestrictScalars_map_eq (ψ ≫ e'.hom) (by
      rw [← he', ← Category.assoc]
      congr 1
      exact hg.injective (by rw [← hj.app_map_app, h, NatTrans.naturality_apply, hy,
        ← Functor.map_comp_apply]))
    exact ⟨ψ', (hψ ψ').2 (by rw [hψ', Category.assoc, Iso.hom_inv_id, Category.comp_id, h])⟩
  · rintro ⟨ψ', h⟩
    exact ⟨_, (hψ ψ').1 h⟩

variable [Fact p.Prime]

/-- **Composition of open charts.** Let `g ∈ G(S)` be an open chart of `G` and `v` an open chart of
the fibre of `π : F ⟶ G` over `g`. Then the point of `F` given by `v` is an open chart of `F`. -/
theorem isOpenChart (hj : IsFiber π g j) (hg : IsOpenChart g)
    {E : PerfectFpAlgCat.{u} p S.obj} {v : H.obj E} (hv : IsOpenChart v) :
    IsOpenChart (F := F) (E := (perfectRestrictScalars (algebraMap R S.obj)).obj E)
      (j.app E v) where
  injective h := hj.eq_of_map_app_eq hg hv h
  exists_ideal {A} y := by
    -- The locus in `A` where the image of `y` in `G` factors through `g`.
    obtain ⟨I, hI⟩ := hg.exists_ideal (π.app A y)
    let P ⦃B : CommAlgCat.{u} R⦄ (hB : isPerfectFpAlgebra p B) (φ : A.obj ⟶ B) : Prop :=
      ∃ ψ : (perfectRestrictScalars (algebraMap R S.obj)).obj E ⟶ ⟨B, hB⟩,
        F.map ψ (j.app E v) = F.map (ObjectProperty.homMk φ : A ⟶ ⟨B, hB⟩) y
    refine (exists_ideal_forall_iff_map_eq_top (fun _ hB b ↦ hB.localizationAway b) A.property
      (I := I) (P := P) ?_ ?_).imp fun J hJ B φ ↦ hJ B.property φ.hom
    · rintro B hB φ ⟨ψ, h⟩
      let φ' : A ⟶ ⟨B, hB⟩ := ObjectProperty.homMk φ
      have h' : G.map (perfectStructureMap E ≫ ψ) g = G.map φ' (π.app A y) := by
        rw [← hj.app_map_app, h, NatTrans.naturality_apply]
      exact (hI φ').1 ⟨_, h'⟩
    · intro B hB φ hφ
      let φ' : A ⟶ ⟨B, hB⟩ := ObjectProperty.homMk φ
      obtain ⟨θ, hθ⟩ := (hI φ').2 hφ
      obtain ⟨J, hJ⟩ := hj.exists_ideal_of_app_eq hg hv (F.map φ' y) θ
        ((NatTrans.naturality_apply π _ _).trans hθ.symm)
      refine ⟨J, fun C hC χ ↦ ?_⟩
      let χ' : (⟨B, hB⟩ : PerfectFpAlgCat.{u} p R) ⟶ ⟨C, hC⟩ := ObjectProperty.homMk χ
      have hcomp : (ObjectProperty.homMk (φ ≫ χ) : A ⟶ ⟨C, hC⟩) = φ' ≫ χ' :=
        ObjectProperty.hom_ext _ rfl
      refine Iff.trans (exists_congr fun ψ ↦ ?_) (hJ χ')
      rw [hcomp, Functor.map_comp_apply]

/-- The perfect `A`-algebras whose structure map belongs to a sieve `T` on `A`, as a sieve on `A` in
the category of perfect `A`-algebras. -/
private noncomputable def overSieve {A : PerfectFpAlgCat.{u} p R} (T : Sieve (op A)) :
    Sieve (op (PerfectFpAlgCat.self A)) where
  arrows B _ := T (perfectStructureMap B.unop).op
  downward_closed {_ _} _ hB f := by
    rw [← perfectStructureMap_comp_map f.unop]
    exact T.downward_closed hB _

/-- If `T` is a covering sieve on `A`, then `overSieve T` is a covering sieve. -/
private theorem overSieve_mem {A : PerfectFpAlgCat.{u} p R} {T : Sieve (op A)}
    (hT : T ∈ perfectZariskiTopology p R (op A)) :
    overSieve T ∈ perfectZariskiTopology p A.obj (op (PerfectFpAlgCat.self A)) :=
  mem_perfectZariskiTopology_iff.2 fun m hm ↦ by
    obtain ⟨a, ham, ha⟩ := mem_perfectZariskiTopology_iff.1 hT m hm
    refine ⟨a, ham, fun B φ hφ ↦ ha (perfectStructureMap B) ?_⟩
    exact ((perfectStructureMap_hom_hom_apply B a).trans (φ.hom.hom.commutes a).symm) ▸ hφ

/-- Compatible points of `F` whose images in `G` glue to `g` glue to a point of the fibre over `g`,
when this fibre is a sheaf. -/
private theorem existsUnique_isAmalgamation {A : PerfectFpAlgCat.{u} p R}
    {T : Sieve (op A)} (hT : T ∈ perfectZariskiTopology p R (op A))
    {x : Presieve.FamilyOfElements (unopUnop _ ⋙ F) T.arrows} (hx : x.Compatible) {g : G.obj A}
    (hg : ∀ ⦃B : PerfectFpAlgCat.{u} p R⦄ (φ : A ⟶ B) (hφ : T φ.op),
      π.app B (x φ.op hφ) = G.map φ g)
    {H : PerfectFpAlgCat.{u} p A.obj ⥤ Type u}
    {j : H ⟶ perfectRestrictScalars (algebraMap R A.obj) ⋙ F} (hj : IsFiber π g j)
    (hH : Presieve.IsSheaf (perfectZariskiTopology p A.obj) (unopUnop _ ⋙ H)) :
    ∃! z : H.obj (PerfectFpAlgCat.self A), ∀ ⦃B : PerfectFpAlgCat.{u} p A.obj⦄
      (χ : PerfectFpAlgCat.self A ⟶ B) (hB : T (perfectStructureMap B).op),
        j.app B (H.map χ z) = x _ hB := by
  have hx₀ {B : (PerfectFpAlgCat.{u} p A.obj)ᵒᵖ} (hB : T (perfectStructureMap B.unop).op) :
      ∃ z, j.app B.unop z = x _ hB := hj.mem_range_iff.2 (hg _ hB)
  choose x₀ hx₀ using @hx₀
  obtain ⟨z, hz, hzuniq⟩ := hH (overSieve T) (overSieve_mem hT) (fun B _ hB ↦ x₀ hB)
    fun B B' U f f' _ _ h h' _ ↦ hj.injective _ <| by
      refine (NatTrans.naturality_apply j f.unop _).trans (.trans ?_
        (NatTrans.naturality_apply j f'.unop _).symm)
      refine (congrArg _ (hx₀ h)).trans (.trans ?_ (congrArg _ (hx₀ h')).symm)
      exact hx ((perfectRestrictScalars _).map f.unop).op
        ((perfectRestrictScalars _).map f'.unop).op h h' (Quiver.Hom.unop_inj
          ((perfectStructureMap_comp_map _).trans (perfectStructureMap_comp_map _).symm))
  refine ⟨z, fun B χ hB ↦ (congrArg _ (hz χ.op hB)).trans (hx₀ hB), fun z' hz' ↦ ?_⟩
  exact hzuniq _ fun B f hB ↦ hj.injective _ ((hz' f.unop hB).trans (hx₀ hB).symm)

end IsFiber

/-- **Sheaves fibred over a sheaf.** If `G` is a Zariski sheaf and the fibre of `π : F ⟶ G` over
every point of `G` is a Zariski sheaf, then `F` is a Zariski sheaf. -/
theorem isSheaf_of_isFiber [Fact p.Prime]
    (hG : Presieve.IsSheaf (perfectZariskiTopology p R) (unopUnop _ ⋙ G))
    (hπ : ∀ (S : PerfectFpAlgCat.{u} p R) (g : G.obj S),
      ∃ (H : PerfectFpAlgCat.{u} p S.obj ⥤ Type u)
        (j : H ⟶ perfectRestrictScalars (algebraMap R S.obj) ⋙ F), IsFiber π g j ∧
          Presieve.IsSheaf (perfectZariskiTopology p S.obj) (unopUnop _ ⋙ H)) :
    Presieve.IsSheaf (perfectZariskiTopology p R) (unopUnop _ ⋙ F) := by
  intro A T hT x hx
  -- Glue the images in `G`, then glue the points themselves in the fibre over the result.
  obtain ⟨g, hg, hguniq⟩ := hG T hT _ (hx.map (Functor.whiskerLeft (unopUnop _) π))
  obtain ⟨H, j, hj, hH⟩ := hπ A.unop g
  obtain ⟨z, hz, hzuniq⟩ :=
    hj.existsUnique_isAmalgamation hT hx (fun B φ hφ ↦ (hg φ.op hφ).symm) hH
  let σ := asIso (perfectStructureMap (PerfectFpAlgCat.self A.unop))
  refine ⟨F.map σ.inv (j.app _ z), fun B φ hφ ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨B', e, he⟩ := exists_iso_perfectRestrictScalars_obj φ.unop
    obtain ⟨χ, hχ⟩ := exists_perfectRestrictScalars_map_eq (T := PerfectFpAlgCat.self A.unop)
      (T' := B') (σ.inv ≫ perfectStructureMap B') (σ.hom_inv_id_assoc _)
    have hB' : T (perfectStructureMap B').op := he ▸ T.downward_closed hφ e.hom.op
    refine (ConcreteCategory.bijective_of_isIso (F.map e.hom)).injective
      (Eq.trans (b := x _ hB') ?_ ?_)
    · rw [← hz χ hB']
      refine .trans ?_ ((NatTrans.naturality_apply j χ z).trans
        (congrArg (fun ψ ↦ F.map ψ (j.app _ z)) hχ)).symm
      rw [← he, Functor.map_comp_apply, Functor.map_comp_apply]
      -- Both sides are now `F.map e.hom (F.map φ.unop _)`.
      rfl
    · have := hx e.hom.op (𝟙 _) hφ hB' (Quiver.Hom.unop_inj (by simpa using he))
      rw [op_id, Functor.map_id_apply] at this
      exact this.symm
  · obtain ⟨z', hz'⟩ := (hj.mem_range_iff (y := F.map σ.hom y)).2 (by
      rw [NatTrans.naturality_apply]
      exact congrArg _ (hguniq _ (hy.map (Functor.whiskerLeft (unopUnop _) π))))
    have : z' = z := hzuniq _ fun B χ hB ↦ by
      rw [NatTrans.naturality_apply, hz', Functor.comp_map, ← Functor.map_comp_apply]
      exact (congrArg (fun χ ↦ F.map χ y) (perfectStructureMap_comp_map χ)).trans (hy _ hB)
    rw [← this, hz', ← Functor.map_comp_apply, σ.hom_inv_id, Functor.map_id_apply]

/-- **Perfect schemes fibred over a perfect scheme.** Let `π : F ⟶ G` be a map of functors on
perfect `R`-algebras of characteristic `p`. If `G` is locally corepresentable and the fibre of `π`
over every point of `G` is locally corepresentable, then `F` is locally corepresentable. -/
theorem IsLocallyCorepresentable.of_isFiber [Fact p.Prime] (hG : IsLocallyCorepresentable G)
    (hπ : ∀ (S : PerfectFpAlgCat.{u} p R) (g : G.obj S),
      ∃ (H : PerfectFpAlgCat.{u} p S.obj ⥤ Type u)
        (j : H ⟶ perfectRestrictScalars (algebraMap R S.obj) ⋙ F),
        IsFiber π g j ∧ IsLocallyCorepresentable H) : IsLocallyCorepresentable F where
  isSheaf := isSheaf_of_isFiber hG.isSheaf fun S g ↦
    let ⟨H, j, hj, hH⟩ := hπ S g
    ⟨H, j, hj, hH.isSheaf⟩
  exists_cover := by
    obtain ⟨ι, S, g, hg, hcov⟩ := hG.exists_cover
    choose H j hj hH using fun i ↦ hπ (S i) (g i)
    choose κ E v hv hcovH using fun i ↦ (hH i).exists_cover
    refine ⟨Σ i, κ i, _, fun k ↦ (j k.1).app _ (v k.1 k.2),
      fun k ↦ (hj k.1).isOpenChart (hg k.1) (hv k.1 k.2), fun K hK y ↦ ?_⟩
    obtain ⟨i, θ, hθ⟩ := hcov K hK (π.app K y)
    obtain ⟨T, e, z, _, hz⟩ := (hj i).exists_app_eq hθ.symm
    have hT : IsField T.obj :=
      (algEquivOfIso ((isPerfectFpAlgebra p).ι.mapIso e)).symm.toMulEquiv.isField hK
    obtain ⟨k, φ, hφ⟩ := hcovH i T hT z
    refine ⟨⟨i, k⟩, (perfectRestrictScalars _).map φ ≫ e.inv, ?_⟩
    have := (NatTrans.naturality_apply (j i) φ (v i k)).symm.trans ((congrArg _ hφ).trans hz)
    rw [Functor.map_comp_apply]
    refine (congrArg _ this).trans ?_
    rw [← Functor.map_comp_apply, e.hom_inv_id, Functor.map_id_apply]

end TauCeti.FunctorOfPoints.Perfect
