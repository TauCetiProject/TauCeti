/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.LocallyCorepresentable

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

## Main results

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

universe u

namespace TauCeti.FunctorOfPoints.Perfect

variable {p : ℕ} {R : Type u} [CommRing R] {F G : PerfectFpAlgCat.{u} p R ⥤ Type u}

/-- A functor `H` on perfect `S`-algebras, with a natural map `j` from `H` to the restriction of
`F`, is the *fibre* of `π : F ⟶ G` over a point `g ∈ G(S)` when `j` identifies `H(T)`, for every
perfect `S`-algebra `T`, with the points of `F(T)` which `π` sends to the extension of `g` along
`S → T`. -/
structure IsFiber (π : F ⟶ G) {S : PerfectFpAlgCat.{u} p R} (g : G.obj S)
    {H : PerfectFpAlgCat.{u} p S.obj ⥤ Type u}
    (j : H ⟶ perfectRestrictScalars (algebraMap R S.obj) ⋙ F) : Prop where
  injective (T : PerfectFpAlgCat.{u} p S.obj) : Function.Injective (j.app T)
  mem_range_iff {T : PerfectFpAlgCat.{u} p S.obj}
    {y : F.obj ((perfectRestrictScalars (algebraMap R S.obj)).obj T)} :
    y ∈ Set.range (j.app T) ↔ π.app _ y = G.map (perfectStructureMap T) g

variable {π : F ⟶ G}

/-- A functor sends an isomorphism to an injective map. -/
private theorem map_iso_hom_injective {A B : PerfectFpAlgCat.{u} p R} (e : A ≅ B) :
    Function.Injective (F.map e.hom) :=
  (F.mapIso e).toEquiv.injective

namespace IsFiber

variable {S : PerfectFpAlgCat.{u} p R} {g : G.obj S} {H : PerfectFpAlgCat.{u} p S.obj ⥤ Type u}
  {j : H ⟶ perfectRestrictScalars (algebraMap R S.obj) ⋙ F}

/-- Points of the fibre over `g` map to the extensions of `g`. -/
theorem app_app (hj : IsFiber π g j) {T : PerfectFpAlgCat.{u} p S.obj} (z : H.obj T) :
    π.app _ (j.app T z) = G.map (perfectStructureMap T) g :=
  hj.mem_range_iff.1 ⟨z, rfl⟩

/-- A map out of a point of the fibre covers the composite with the structure map. -/
theorem app_map_app (hj : IsFiber π g j) {T : PerfectFpAlgCat.{u} p S.obj} (z : H.obj T)
    {A : PerfectFpAlgCat.{u} p R}
    (ψ : (perfectRestrictScalars (algebraMap R S.obj)).obj T ⟶ A) :
    π.app A (F.map ψ (j.app T z)) = G.map (perfectStructureMap T ≫ ψ) g := by
  rw [NatTrans.naturality_apply, hj.app_app, ← Functor.map_comp_apply]

/-- An open chart of `G` and an open chart `v` of the fibre over it determine a map
`Hom(E, -) → F` which is injective. -/
theorem eq_of_map_app_eq (hj : IsFiber π g j) (hg : IsOpenChart g)
    {E : PerfectFpAlgCat.{u} p S.obj} {v : H.obj E} (hv : IsOpenChart v)
    {A : PerfectFpAlgCat.{u} p R}
    {φ ψ : (perfectRestrictScalars (algebraMap R S.obj)).obj E ⟶ A}
    (h : F.map φ (j.app E v) = F.map ψ (j.app E v)) : φ = ψ := by
  have hθ : perfectStructureMap E ≫ φ = perfectStructureMap E ≫ ψ :=
    hg.injective (by rw [← hj.app_map_app, ← hj.app_map_app, h])
  obtain ⟨T, e, he⟩ := exists_iso_perfectRestrictScalars_obj (perfectStructureMap E ≫ φ)
  obtain ⟨φ', hφ'⟩ := exists_perfectRestrictScalars_map_eq (φ ≫ e.hom)
    ((Category.assoc _ _ _).symm.trans he)
  obtain ⟨ψ', hψ'⟩ := exists_perfectRestrictScalars_map_eq (ψ ≫ e.hom)
    ((Category.assoc _ _ _).symm.trans (hθ ▸ he))
  have : φ' = ψ' := hv.injective <| hj.injective T <| by
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, Functor.comp_map, Functor.comp_map,
      hφ', hψ', Functor.map_comp_apply, Functor.map_comp_apply, h]
  rw [← cancel_mono e.hom, ← hφ', ← hψ', this]

/-- Let `g` be an open chart of `G` and `v` an open chart of the fibre over `g`. If the image of
`y ∈ F(A)` factors through `g`, then the locus where `y` factors through `v` is open. -/
theorem exists_ideal_of_app_eq (hj : IsFiber π g j) (hg : IsOpenChart g)
    {E : PerfectFpAlgCat.{u} p S.obj} {v : H.obj E} (hv : IsOpenChart v)
    {A : PerfectFpAlgCat.{u} p R} (y : F.obj A) (θ : S ⟶ A) (hy : π.app A y = G.map θ g) :
    ∃ I : Ideal A.obj, ∀ {B : PerfectFpAlgCat.{u} p R} (φ : A ⟶ B),
      (∃ ψ, F.map ψ (j.app E v) = F.map φ y) ↔ I.map (φ.hom.hom : A.obj →+* B.obj) = ⊤ := by
  obtain ⟨T, e, he⟩ := exists_iso_perfectRestrictScalars_obj θ
  obtain ⟨z, hz⟩ := (hj.mem_range_iff (y := F.map e.hom y)).2 (by
    rw [NatTrans.naturality_apply, hy, ← Functor.map_comp_apply, he])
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
      ← (map_iso_hom_injective (F := F) e').eq_iff, ← Functor.map_comp_apply F (_ ≫ _) e'.hom,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hideal : I.map (χ.hom.hom : T.obj →+* T'.obj) = ⊤ ↔
      (I.map e.inv.hom.hom.toRingHom).map (φ.hom.hom : A.obj →+* B.obj) = ⊤ := by
    have h₁ : (χ.hom.hom : T.obj →+* T'.obj) = e'.hom.hom.hom.toRingHom.comp
        ((φ.hom.hom : A.obj →+* B.obj).comp e.inv.hom.hom.toRingHom) :=
      congrArg (fun χ ↦ χ.hom.hom.toRingHom) hχ
    have h₂ : (e'.inv.hom.hom.toRingHom.comp e'.hom.hom.hom.toRingHom) = RingHom.id B.obj :=
      congrArg (fun χ ↦ χ.hom.hom.toRingHom) e'.hom_inv_id
    rw [h₁, ← Ideal.map_map, ← Ideal.map_map]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Ideal.map_top]⟩
    rw [← Ideal.map_id (Ideal.map (φ.hom.hom : A.obj →+* B.obj) _), ← h₂, ← Ideal.map_map, h,
      Ideal.map_top]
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

/-- Over a field, an ideal generates the unit ideal exactly when some element of it is nonzero. -/
private theorem map_eq_top_iff_of_isField {A K : PerfectFpAlgCat.{u} p R} (hK : IsField K.obj)
    (φ : A ⟶ K) {I : Ideal A.obj} :
    I.map (φ.hom.hom : A.obj →+* K.obj) = ⊤ ↔ ∃ a ∈ I, φ.hom.hom a ≠ 0 := by
  let := hK.toField
  constructor
  · intro h
    by_contra! h0
    exact bot_ne_top (((Ideal.map_eq_bot_iff_le_ker _).2 h0).symm.trans h)
  · rintro ⟨a, ha, h0⟩
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha) (Ne.isUnit h0)

variable [Fact p.Prime]

section Glue

variable {A : PerfectFpAlgCat.{u} p R} {I : Ideal A.obj}
  {P : ∀ ⦃B : PerfectFpAlgCat.{u} p R⦄, (A ⟶ B) → Prop}
  (hPI : ∀ ⦃B : PerfectFpAlgCat.{u} p R⦄ (φ : A ⟶ B),
    P φ → I.map (φ.hom.hom : A.obj →+* B.obj) = ⊤)
  (hloc : ∀ ⦃B : PerfectFpAlgCat.{u} p R⦄ (φ : A ⟶ B),
    I.map (φ.hom.hom : A.obj →+* B.obj) = ⊤ → ∃ J : Ideal B.obj,
      ∀ ⦃C : PerfectFpAlgCat.{u} p R⦄ (χ : B ⟶ C),
        P (φ ≫ χ) ↔ J.map (χ.hom.hom : B.obj →+* C.obj) = ⊤)

include hPI hloc

/-- Let `P` be a condition on the maps out of `A` which implies that `I` generates the unit ideal,
and which is an open condition over every algebra in which `I` does so. Then `P` is cut out on maps
to fields by an ideal contained in `I`. -/
private theorem exists_ideal_le_forall_isField : ∃ J ≤ I, ∀ ⦃K : PerfectFpAlgCat.{u} p R⦄,
    IsField K.obj → ∀ φ : A ⟶ K, P φ ↔ J.map (φ.hom.hom : A.obj →+* K.obj) = ⊤ := by
  let L (a : A.obj) : PerfectFpAlgCat.{u} p R :=
    ⟨of R (Localization.Away a), A.property.localizationAway a⟩
  let q (a : A.obj) : A ⟶ L a := ObjectProperty.homMk (principalLocalizationMap A.obj a)
  have hq (a : A.obj) {B : PerfectFpAlgCat.{u} p R} (φ : A ⟶ B) (h : IsUnit (φ.hom.hom a)) :
      ∃ φ' : L a ⟶ B, q a ≫ φ' = φ :=
    ⟨ObjectProperty.homMk (awayLift a φ.hom h),
      ObjectProperty.hom_ext _ (principalLocalizationMap_awayLift a φ.hom h)⟩
  have hJ (a : I) : ∃ J : Ideal (L a).obj, ∀ ⦃B : PerfectFpAlgCat.{u} p R⦄ (φ : L a ⟶ B),
      P (q a ≫ φ) ↔ J.map (φ.hom.hom : (L a).obj →+* B.obj) = ⊤ :=
    hloc (q a) <| Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ a.property)
      (isUnit_principalLocalizationMap_comp_apply _ (𝟙 _))
  choose J hJ using hJ
  let s : Set A.obj := {c | ∃ (a : I) (b : A.obj), (q a).hom.hom b ∈ J a ∧ c = a * b}
  refine ⟨Ideal.span s, Ideal.span_le.2 ?_, fun K hK φ ↦ ?_⟩
  · rintro _ ⟨a, b, _, rfl⟩
    exact I.mul_mem_right b a.property
  let := hK.toField
  constructor
  · intro h
    obtain ⟨a, ha, ha0⟩ := (map_eq_top_iff_of_isField hK φ).1 (hPI φ h)
    obtain ⟨φ', rfl⟩ := hq a φ (Ne.isUnit ha0)
    obtain ⟨c, hc, hc0⟩ := (map_eq_top_iff_of_isField hK φ').1 ((hJ ⟨a, ha⟩ φ').1 h)
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj a c
    have hqa (x : A.obj) : (q a).hom.hom x = algebraMap A.obj (Localization.Away a) x :=
      principalLocalizationMap_hom_apply A.obj a x
    rw [← hqa, ← hqa] at hb
    refine (map_eq_top_iff_of_isField hK _).2 ⟨a * b, Ideal.subset_span ⟨⟨a, ha⟩, b, ?_, rfl⟩, ?_⟩
    · exact hb ▸ (J ⟨a, ha⟩).mul_mem_right _ hc
    · have hb' : (q a ≫ φ').hom.hom b = φ'.hom.hom c * (q a ≫ φ').hom.hom a ^ n :=
        (congrArg φ'.hom.hom hb.symm).trans (by rw [map_mul, map_pow]; rfl)
      rw [map_mul, hb']
      exact mul_ne_zero ha0 (mul_ne_zero hc0 (pow_ne_zero n ha0))
  · intro h
    obtain ⟨_, ⟨a, b, hb, rfl⟩, h0⟩ : ∃ c ∈ s, φ.hom.hom c ≠ 0 := by
      by_contra! h0
      obtain ⟨c, hc, hc0⟩ := (map_eq_top_iff_of_isField hK φ).1 h
      exact hc0 (Ideal.span_le (I := RingHom.ker (φ.hom.hom : A.obj →+* K.obj)).2 h0 hc)
    rw [map_mul] at h0
    obtain ⟨φ', rfl⟩ := hq a φ (Ne.isUnit (left_ne_zero_of_mul h0))
    exact (hJ a φ').2 ((map_eq_top_iff_of_isField hK φ').2 ⟨_, hb, right_ne_zero_of_mul h0⟩)

/-- Let `P` be a condition on the maps out of `A` which is stable under composition, which implies
that `I` generates the unit ideal, and which is an open condition over every algebra in which `I`
does so. Then `P` is an open condition: an open subscheme of an open subscheme is open. -/
private theorem exists_ideal_of_forall_map_eq_top
    (hP : ∀ ⦃B C : PerfectFpAlgCat.{u} p R⦄ (φ : A ⟶ B) (χ : B ⟶ C), P φ → P (φ ≫ χ)) :
    ∃ J : Ideal A.obj, ∀ ⦃B : PerfectFpAlgCat.{u} p R⦄ (φ : A ⟶ B),
      P φ ↔ J.map (φ.hom.hom : A.obj →+* B.obj) = ⊤ := by
  obtain ⟨J, hJI, hJ⟩ := exists_ideal_le_forall_isField hPI hloc
  refine ⟨J, fun B φ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · refine PerfectFpAlgCat.eq_top_of_forall_map_toResidueField_eq_top fun m _ ↦ ?_
    rw [Ideal.map_map]
    exact (hJ (B.isField_residueField m) (φ ≫ B.toResidueField m)).1 (hP φ (B.toResidueField m) h)
  · obtain ⟨J', hJ'⟩ := hloc φ (top_le_iff.1 (h.symm.trans_le (Ideal.map_mono hJI)))
    have : J' = ⊤ := PerfectFpAlgCat.eq_top_of_forall_map_toResidueField_eq_top fun m _ ↦
      (hJ' (B.toResidueField m)).1 <|
        (hJ (B.isField_residueField m) (φ ≫ B.toResidueField m)).2 <|
          (Ideal.map_map _ _).symm.trans ((congrArg _ h).trans (Ideal.map_top _))
    exact Category.comp_id φ ▸ (hJ' (𝟙 B)).2 (by rw [this, Ideal.map_top])

end Glue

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
    refine (exists_ideal_of_forall_map_eq_top (I := I)
      (P := fun _ φ ↦ ∃ ψ, F.map ψ (j.app E v) = F.map φ y) ?_ ?_ ?_).imp fun _ h _ φ ↦ h φ
    · rintro B φ ⟨ψ, h⟩
      exact (hI φ).1 ⟨perfectStructureMap E ≫ ψ, by
        rw [← hj.app_map_app, h, NatTrans.naturality_apply]⟩
    · intro B φ hφ
      obtain ⟨θ, hθ⟩ := (hI φ).2 hφ
      simpa only [Functor.map_comp_apply] using hj.exists_ideal_of_app_eq hg hv (F.map φ y) θ
        ((NatTrans.naturality_apply π _ _).trans hθ.symm)
    · rintro B C φ χ ⟨ψ, h⟩
      exact ⟨ψ ≫ χ, by rw [Functor.map_comp_apply, h, Functor.map_comp_apply]⟩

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
    refine map_iso_hom_injective e (Eq.trans (b := x _ hB') ?_ ?_)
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
    obtain ⟨T, e, he⟩ := exists_iso_perfectRestrictScalars_obj θ
    obtain ⟨z, hz⟩ := ((hj i).mem_range_iff (y := F.map e.hom y)).2 (by
      rw [NatTrans.naturality_apply, ← hθ, ← Functor.map_comp_apply, he])
    have hT : IsField T.obj :=
      (algEquivOfIso ((isPerfectFpAlgebra p).ι.mapIso e)).symm.toMulEquiv.isField hK
    obtain ⟨k, φ, hφ⟩ := hcovH i T hT z
    refine ⟨⟨i, k⟩, (perfectRestrictScalars _).map φ ≫ e.inv, ?_⟩
    have := (NatTrans.naturality_apply (j i) φ (v i k)).symm.trans ((congrArg _ hφ).trans hz)
    rw [Functor.map_comp_apply]
    refine (congrArg _ this).trans ?_
    rw [← Functor.map_comp_apply, e.hom_inv_id, Functor.map_id_apply]

end TauCeti.FunctorOfPoints.Perfect
