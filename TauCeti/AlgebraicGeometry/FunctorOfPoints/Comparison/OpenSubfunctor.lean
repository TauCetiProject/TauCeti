/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.ResidueField
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosedSubfunctor
public import TauCeti.RingTheory.Spectrum.Prime.BasicOpenCover

/-!
# Opens of an LRS-scheme are open subfunctors of its points functor

For an LRS-scheme `X` over `Spec R`, an open `U` of `X` gives the subfunctor of the points functor
of `X` of the points `Spec A ⟶ X` that land in `U`. This file shows that it is an open subfunctor
in the native sense of `TauCeti.FunctorOfPoints.IsOpenSubfunctor`, and that `U ↦ (points in U)` is
an order isomorphism from the opens of `X` to the open subfunctors of the points functor. It then
characterizes open immersions and open covers through points. These are comparison results: the
native theory does not use them.

The inverse sends an open subfunctor `G` to the set of points of `X` whose canonical point
`Spec κ(x) ⟶ X` lies in `G`. Membership in `G` of a point with values in a field depends only on
the underlying point of `X`, since every such point factors through a residue field, and the ideal
cutting out `G` there is `⊥` or `⊤`. A point `x ∈ X(A)` lies in `G` iff its restrictions to all
residue fields of `A` do.

## Main declarations

* `TauCeti.CommAlgCat.openPoints`: the subfunctor of points landing in an open `U`, an open
  subfunctor by `TauCeti.CommAlgCat.isOpenSubfunctor_openPoints`.
* `TauCeti.CommAlgCat.opensEquivOpenSubfunctor`: opens of `X` are the open subfunctors of the
  points functor of `X`.
* `TauCeti.CommAlgCat.isOpenImmersion_iff_pointsFunctor`: a morphism over `Spec R` is an open
  immersion iff its map of points functors is, up to isomorphism of the source, the inclusion of an
  open subfunctor.
* `TauCeti.CommAlgCat.iSup_eq_top_iff_jointlySurjectiveZariski`: a family of opens covers `X` iff
  the corresponding open subfunctors are Zariski-jointly surjective, with the two directions
  `jointlySurjectiveZariski_openPoints_of_iSup_eq_top` and
  `iSup_eq_top_of_jointlySurjectiveZariski_openPoints`.
* `TauCeti.CommAlgCat.openSubfunctor_eq_preimage_openPoints`: on `Spec A`, the native affine open
  subfunctor `D(I)` is the subfunctor of points landing in the complement of `V(I)`.

## References

* [N. P. Strickland, *Formal schemes and formal groups*, §§2.3, 3](
  https://arxiv.org/abs/math/0011121)
* M. Demazure, P. Gabriel, *Groupes algébriques I*, I.1.3.6.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace TauCeti.CommAlgCat

open _root_.CommAlgCat TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R] {X : Over (Spec (CommRingCat.of R))}

/-! ### Residue-field points -/

variable (X) in
/-- The `R`-algebra structure on the residue field `κ(x)` of a point `x` of an LRS-scheme `X` over
`Spec R`, through the structure morphism `Spec κ(x) ⟶ X ⟶ Spec R`. -/
noncomputable abbrev residueFieldAlgebra (x : X.left) : Algebra R (X.left.residueField x) :=
  (Spec.preimage (X.left.fromSpecResidueField x ≫ X.hom)).hom.toAlgebra

variable (X) in
/-- The residue field `κ(x)` of a point `x` of `X`, as an `R`-algebra. -/
noncomputable abbrev residueFieldAlg (x : X.left) : CommAlgCat.{u} R :=
  letI := residueFieldAlgebra X x
  CommAlgCat.of R (X.left.residueField x)

variable (X) in
/-- The canonical point `Spec κ(x) ⟶ X` over `Spec R` of a point `x` of `X`. -/
noncomputable def residuePoint (x : X.left) :
    ((pointsFunctor R).obj X).obj (op (op (residueFieldAlg X x))) :=
  Over.homMk (X.left.fromSpecResidueField x) (Spec.map_preimage _).symm

@[simp]
theorem residuePoint_left (x : X.left) :
    (residuePoint X x).left = X.left.fromSpecResidueField x :=
  (rfl)

/-- The underlying point of `X` of a point `Spec K ⟶ X` with values in a field `K`. -/
noncomputable abbrev fieldPointImage {K : Type u} [Field K] [Algebra R K]
    (y : ((pointsFunctor R).obj X).obj (op (op (CommAlgCat.of R K)))) : X.left :=
  (show Spec (CommRingCat.of K) ⟶ X.left from y.left) (IsLocalRing.closedPoint K)

/-- **Field-valued points factor through residue fields.** A point `y : Spec K ⟶ X` over
`Spec R`, for a field `K`, is the restriction of the residue-field point of its image along an
`R`-algebra map `κ(y) ⟶ K`. -/
theorem exists_map_residuePoint_eq {K : Type u} [Field K] [Algebra R K]
    (y : ((pointsFunctor R).obj X).obj (op (op (CommAlgCat.of R K)))) :
    ∃ φ : residueFieldAlg X (fieldPointImage y) ⟶ CommAlgCat.of R K,
      ((pointsFunctor R).obj X).map φ.op.op (residuePoint X _) = y := by
  let f : Spec (CommRingCat.of K) ⟶ X.left := y.left
  let ι := X.left.descResidueField (Scheme.stalkClosedPointTo f)
  have hι : Spec.map ι ≫ X.left.fromSpecResidueField (fieldPointImage y) = f :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K X.left f
  let m : (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R K)) ⟶
      (algSpec (CommRingCat.of R)).obj (op (residueFieldAlg X (fieldPointImage y))) :=
    Over.homMk (Spec.map ι) (by
      change Spec.map ι ≫ Spec.map (Spec.preimage _) = _
      rw [Spec.map_preimage, reassoc_of% hι]
      exact Over.w y)
  refine ⟨((algSpec.fullyFaithful (R := CommRingCat.of R)).preimage m).unop, ?_⟩
  change (algSpec (CommRingCat.of R)).map
    ((algSpec.fullyFaithful (R := CommRingCat.of R)).preimage m) ≫ residuePoint X _ = y
  rw [Functor.FullyFaithful.map_preimage]
  ext1
  exact hι

/-- **Membership of field-valued points depends only on their image.** For an open subfunctor `G`
of the points functor of `X`, a point `y : Spec K ⟶ X` with values in a field lies in `G` iff the
residue-field point of its image does. -/
theorem mem_iff_residuePoint_mem {G : Subfunctor ((pointsFunctor R).obj X)}
    (hG : IsOpenSubfunctor G) {K : Type u} [Field K] [Algebra R K]
    (y : ((pointsFunctor R).obj X).obj (op (op (CommAlgCat.of R K)))) :
    y ∈ G.obj _ ↔ residuePoint X (fieldPointImage y) ∈ G.obj _ := by
  obtain ⟨φ, hφ⟩ := exists_map_residuePoint_eq y
  obtain ⟨I, hI⟩ := (isOpenSubfunctor_iff G).1 hG _ (residuePoint X (fieldPointImage y))
  have h1 : residuePoint X (fieldPointImage y) ∈ G.obj _ ↔ I = ⊤ := by
    simpa using hI _ (𝟙 _)
  have h2 : y ∈ G.obj _ ↔ I.map φ.hom = ⊤ := by
    rw [← hI _ φ, hφ]
  rw [h1, h2]
  rcases Ideal.eq_bot_or_top I with rfl | rfl
  · simp
  · simpa using Ideal.map_top φ.hom

/-! ### Restriction to residue fields of the test algebra -/

/-- The residue field `κ(p)` of a prime `p` of an `R`-algebra `A`, as an `R`-algebra. -/
noncomputable abbrev primeResidueField {A : CommAlgCat.{u} R} (p : PrimeSpectrum A) :
    CommAlgCat.{u} R :=
  CommAlgCat.of R p.asIdeal.ResidueField

/-- The quotient map `A ⟶ κ(p)` to the residue field of a prime `p` of `A`. -/
noncomputable abbrev toPrimeResidueField {A : CommAlgCat.{u} R} (p : PrimeSpectrum A) :
    A ⟶ primeResidueField p :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom R A p.asIdeal.ResidueField)

/-- The restriction of a point `x : Spec A ⟶ X` to the residue field `κ(p)` lies over the point
`x(p)` of `X`. -/
theorem fieldPointImage_map_toPrimeResidueField {A : CommAlgCat.{u} R}
    (x : ((pointsFunctor R).obj X).obj (op (op A))) (p : PrimeSpectrum A) :
    fieldPointImage (((pointsFunctor R).obj X).map (toPrimeResidueField p).op.op x) =
      (show Spec (CommRingCat.of A) ⟶ X.left from x.left) p := by
  change (show Spec (CommRingCat.of A) ⟶ X.left from x.left)
    ((Spec.map (CommRingCat.ofHom (algebraMap A p.asIdeal.ResidueField)))
      (IsLocalRing.closedPoint p.asIdeal.ResidueField)) = _
  congr 1
  apply PrimeSpectrum.ext
  change Ideal.comap (algebraMap A p.asIdeal.ResidueField) (IsLocalRing.maximalIdeal _) = p.asIdeal
  rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot,
    Ideal.ker_algebraMap_residueField]

/-- Along the residue field `κ(p)`, the condition `I.map φ = ⊤` cutting out an open subfunctor
says that `I` is not contained in `p`. -/
theorem map_toPrimeResidueField_eq_top_iff {A : CommAlgCat.{u} R} (I : Ideal A)
    (p : PrimeSpectrum A) : I.map (toPrimeResidueField p).hom = ⊤ ↔ ¬ I ≤ p.asIdeal := by
  have h := Ideal.map_eq_bot_iff_le_ker (I := I) (algebraMap A p.asIdeal.ResidueField)
  rw [Ideal.ker_algebraMap_residueField] at h
  change I.map (algebraMap A p.asIdeal.ResidueField) = ⊤ ↔ _
  rcases Ideal.eq_bot_or_top (I.map (algebraMap A p.asIdeal.ResidueField)) with h' | h'
  · simp only [h', bot_ne_top, false_iff, not_not]
    exact h.1 h'
  · simp only [h', true_iff]
    exact fun hle ↦ top_ne_bot (h'.symm.trans (h.2 hle))

/-- **Points of an open subfunctor are detected on residue fields.** A point `x ∈ X(A)` lies in an
open subfunctor `G` iff its restrictions to all residue fields `κ(p)` of `A` do. -/
theorem mem_iff_forall_map_toPrimeResidueField_mem {G : Subfunctor ((pointsFunctor R).obj X)}
    (hG : IsOpenSubfunctor G) {A : CommAlgCat.{u} R}
    (x : ((pointsFunctor R).obj X).obj (op (op A))) :
    x ∈ G.obj _ ↔ ∀ p : PrimeSpectrum A,
      ((pointsFunctor R).obj X).map (toPrimeResidueField p).op.op x ∈ G.obj _ := by
  obtain ⟨I, hI⟩ := (isOpenSubfunctor_iff G).1 hG A x
  have h1 : x ∈ G.obj _ ↔ I = ⊤ := by simpa using hI _ (𝟙 _)
  simp only [hI, h1]
  refine ⟨fun h p ↦ (map_toPrimeResidueField_eq_top_iff I p).2 fun hp ↦
    p.isPrime.ne_top (top_le_iff.1 (h ▸ hp)), fun h ↦ ?_⟩
  by_contra hne
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hne
  exact (map_toPrimeResidueField_eq_top_iff I ⟨m, hm.isPrime⟩).1 (h ⟨m, hm.isPrime⟩) hIm

/-! ### The open subfunctor of an open -/

/-- The image of an ideal `I` along a ring map `f` is the unit ideal iff no prime of the target
pulls back into the zero locus of `I`. -/
theorem _root_.Ideal.map_eq_top_iff_forall_comap_notMem_zeroLocus {A B : Type*} [CommRing A]
    [CommRing B] (f : A →+* B) (I : Ideal A) :
    I.map f = ⊤ ↔ ∀ q : PrimeSpectrum B,
      PrimeSpectrum.comap f q ∉ PrimeSpectrum.zeroLocus (I : Set A) := by
  rw [← PrimeSpectrum.zeroLocus_empty_iff_eq_top, Ideal.map, PrimeSpectrum.zeroLocus_span,
    ← PrimeSpectrum.preimage_comap_zeroLocus, Set.eq_empty_iff_forall_notMem]
  rfl

variable (X) in
/-- The subfunctor of the points functor of `X` of the points `Spec A ⟶ X` landing in an open
`U` of `X`. -/
@[expose] def openPoints (U : X.left.Opens) : Subfunctor ((pointsFunctor R).obj X) where
  obj A := {x | Set.range x.left ⊆ U}
  map {A B} φ x hx := by
    let x' : (algSpec (CommRingCat.of R)).obj A.unop ⟶ X := x
    change Set.range ((algSpec (CommRingCat.of R)).map φ.unop ≫ x').left ⊆ U
    rw [Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    exact (Set.image_subset_range _ _).trans hx

theorem mem_openPoints_iff (U : X.left.Opens) {A : CommAlgCat.{u} R}
    (x : ((pointsFunctor R).obj X).obj (op (op A))) :
    x ∈ (openPoints X U).obj _ ↔ Set.range x.left ⊆ U :=
  Iff.rfl

/-- **The points landing in an open form an open subfunctor.** For a point `x : Spec A ⟶ X`, the
preimage of `U` is `D(I)` for an ideal `I` of `A`, and the restriction of `x` along `φ : A ⟶ B`
lands in `U` iff `I` generates the unit ideal of `B`. -/
theorem isOpenSubfunctor_openPoints (U : X.left.Opens) : IsOpenSubfunctor (openPoints X U) := by
  rw [isOpenSubfunctor_iff]
  intro A x
  let f : Spec (CommRingCat.of A) ⟶ X.left := x.left
  let V : Set (PrimeSpectrum A) := (f ⁻¹ᵁ U : Set (Spec (CommRingCat.of A)))
  obtain ⟨s, hs⟩ := (PrimeSpectrum.isOpen_iff V).1 (f ⁻¹ᵁ U).isOpen
  refine ⟨Ideal.span s, fun B φ ↦ ?_⟩
  change _ ↔ Ideal.map (φ.hom.toRingHom) _ = ⊤
  rw [Ideal.map_eq_top_iff_forall_comap_notMem_zeroLocus, PrimeSpectrum.zeroLocus_span, ← hs,
    mem_openPoints_iff, Set.range_subset_iff]
  refine forall_congr' fun q ↦ ?_
  rw [Set.notMem_compl_iff]
  exact Iff.rfl

/-- A point `x` lies in `openPoints X U` iff all its values `x(p)` lie in `U`. -/
theorem mem_openPoints_iff_forall (U : X.left.Opens) {A : CommAlgCat.{u} R}
    (x : ((pointsFunctor R).obj X).obj (op (op A))) :
    x ∈ (openPoints X U).obj _ ↔
      ∀ p : PrimeSpectrum A, (show Spec (CommRingCat.of A) ⟶ X.left from x.left) p ∈ U :=
  Set.range_subset_iff

/-- The residue-field point of a point of `U` lands in `U`. -/
theorem residuePoint_mem_openPoints_iff (U : X.left.Opens) (x : X.left) :
    residuePoint X x ∈ (openPoints X U).obj _ ↔ x ∈ U := by
  change Set.range (X.left.fromSpecResidueField x) ⊆ U ↔ x ∈ U
  rw [Scheme.range_fromSpecResidueField, Set.singleton_subset_iff, SetLike.mem_coe]

/-- `U ↦ openPoints X U` reflects the order: an open is determined by the points landing in it. -/
theorem openPoints_le_openPoints_iff {U V : X.left.Opens} :
    openPoints X U ≤ openPoints X V ↔ U ≤ V := by
  refine ⟨fun h x hx ↦ ?_, fun h A x hx ↦ (mem_openPoints_iff V x).2
    (((mem_openPoints_iff U x).1 hx).trans h)⟩
  rw [← residuePoint_mem_openPoints_iff] at hx ⊢
  exact h _ hx

/-! ### The open of an open subfunctor -/

/-- The set of points of `X` whose residue-field point lies in a subfunctor `G` of the points
functor of `X`. -/
def openSubfunctorSet (G : Subfunctor ((pointsFunctor R).obj X)) : Set X.left :=
  {x | residuePoint X x ∈ G.obj _}

/-- A point with values in a field lies in an open subfunctor `G` iff its image lies in
`openSubfunctorSet G`. -/
theorem mem_iff_fieldPointImage_mem {G : Subfunctor ((pointsFunctor R).obj X)}
    (hG : IsOpenSubfunctor G) {K : Type u} [Field K] [Algebra R K]
    (y : ((pointsFunctor R).obj X).obj (op (op (CommAlgCat.of R K)))) :
    y ∈ G.obj _ ↔ fieldPointImage y ∈ openSubfunctorSet G :=
  mem_iff_residuePoint_mem hG y

/-- A point `x ∈ X(A)` lies in an open subfunctor `G` iff all its values `x(p)` lie in
`openSubfunctorSet G`. -/
theorem mem_iff_forall_mem_openSubfunctorSet {G : Subfunctor ((pointsFunctor R).obj X)}
    (hG : IsOpenSubfunctor G) {A : CommAlgCat.{u} R}
    (x : ((pointsFunctor R).obj X).obj (op (op A))) :
    x ∈ G.obj _ ↔ ∀ p : PrimeSpectrum A,
      (show Spec (CommRingCat.of A) ⟶ X.left from x.left) p ∈ openSubfunctorSet G := by
  rw [mem_iff_forall_map_toPrimeResidueField_mem hG]
  refine forall_congr' fun p ↦ ?_
  rw [mem_iff_fieldPointImage_mem hG, fieldPointImage_map_toPrimeResidueField]

/-- **The set cut out by an open subfunctor is open.** On an affine chart `Spec B ⟶ X` it is the
basic open set `D(I)` for the ideal `I` cutting out `G` at the chart. -/
theorem isOpen_openSubfunctorSet {G : Subfunctor ((pointsFunctor R).obj X)}
    (hG : IsOpenSubfunctor G) : IsOpen (openSubfunctorSet G) := by
  refine isOpen_iff_forall_mem_open.2 fun x hx ↦ ?_
  let 𝒰 := X.left.affineOpenCover
  let i := 𝒰.idx x
  let f := 𝒰.f i
  let _ : Algebra R (𝒰.X i) := (Spec.preimage (f ≫ X.hom)).hom.toAlgebra
  -- The chart as a point of `X` with values in the `R`-algebra `B = 𝒰.X i`.
  let w : ((pointsFunctor R).obj X).obj (op (op (CommAlgCat.of R (𝒰.X i)))) :=
    Over.homMk f (Spec.map_preimage _).symm
  obtain ⟨I, hI⟩ := (isOpenSubfunctor_iff G).1 hG _ w
  have hpre : f ⁻¹' openSubfunctorSet G =
      ((PrimeSpectrum.zeroLocus (I : Set (𝒰.X i)))ᶜ : Set (PrimeSpectrum (𝒰.X i))) := by
    ext q
    have h := (mem_iff_fieldPointImage_mem hG (((pointsFunctor R).obj X).map
      (toPrimeResidueField (A := CommAlgCat.of R (𝒰.X i)) q).op.op w)).symm
    erw [fieldPointImage_map_toPrimeResidueField] at h
    rw [hI] at h
    exact h.trans (map_toPrimeResidueField_eq_top_iff I q)
  obtain ⟨q, hq⟩ := 𝒰.covers x
  refine ⟨f '' (f ⁻¹' openSubfunctorSet G), Set.image_preimage_subset _ _,
    f.isOpenEmbedding.isOpenMap _ ?_, ⟨q, by rwa [Set.mem_preimage, hq], hq⟩⟩
  rw [hpre]
  exact (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl

/-- The open of `X` cut out by an open subfunctor of its points functor. -/
def openSubfunctorOpens {G : Subfunctor ((pointsFunctor R).obj X)} (hG : IsOpenSubfunctor G) :
    X.left.Opens :=
  ⟨openSubfunctorSet G, isOpen_openSubfunctorSet hG⟩

/-- An open subfunctor is the subfunctor of points landing in the open it cuts out. -/
theorem openPoints_openSubfunctorOpens {G : Subfunctor ((pointsFunctor R).obj X)}
    (hG : IsOpenSubfunctor G) : openPoints X (openSubfunctorOpens hG) = G := by
  ext ⟨⟨A⟩⟩ x
  rw [mem_openPoints_iff_forall, mem_iff_forall_mem_openSubfunctorSet hG]
  rfl

variable (X) in
/-- **Opens are open subfunctors.** The opens `U` of an LRS-scheme `X` over `Spec R` correspond
to the open subfunctors of its points functor, by `U ↦ (x ↦ x lands in U)`, as an order
isomorphism. -/
noncomputable def opensEquivOpenSubfunctor :
    X.left.Opens ≃o {G : Subfunctor ((pointsFunctor R).obj X) // IsOpenSubfunctor G} where
  toFun U := ⟨openPoints X U, isOpenSubfunctor_openPoints U⟩
  invFun G := openSubfunctorOpens G.property
  left_inv _ := le_antisymm
    (openPoints_le_openPoints_iff.1 (openPoints_openSubfunctorOpens _).le)
    (openPoints_le_openPoints_iff.1 (openPoints_openSubfunctorOpens _).ge)
  right_inv G := Subtype.ext (openPoints_openSubfunctorOpens G.property)
  map_rel_iff' := openPoints_le_openPoints_iff

@[simp]
theorem opensEquivOpenSubfunctor_apply_coe (U : X.left.Opens) :
    (opensEquivOpenSubfunctor X U : Subfunctor ((pointsFunctor R).obj X)) = openPoints X U :=
  (rfl)

/-! ### The affine case -/

/-- The open of `Spec A` complementary to the zero locus of an ideal `I`. -/
def zeroLocusComplOpens (A : CommAlgCat.{u} R) (I : Ideal A) :
    ((algSpec (CommRingCat.of R)).obj (op A)).left.Opens :=
  ⟨(PrimeSpectrum.zeroLocus (I : Set A))ᶜ, (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩

/-- **Affine opens.** Under the identification of the points of `Spec A` with the functor
represented by `A`, the points landing in the complement of `V(I)` form the native affine open
subfunctor `D(I)`. -/
theorem openSubfunctor_eq_preimage_openPoints (A : CommAlgCat.{u} R) (I : Ideal A) :
    openSubfunctor A I = (openPoints _ (zeroLocusComplOpens A I)).preimage
      ((pointsFunctorAlgSpecIso R).inv.app (op A)) := by
  ext ⟨⟨B⟩⟩ φ
  obtain ⟨ψ, rfl⟩ : ∃ ψ : A ⟶ B, φ = ψ.op := ⟨φ.unop, rfl⟩
  rw [mem_openSubfunctor_iff, Subfunctor.preimage_obj, Set.mem_preimage,
    pointsFunctorAlgSpecIso_inv_app_app_apply]
  change Ideal.map ψ.hom.toRingHom I = ⊤ ↔
    Set.range ((algSpec (CommRingCat.of R)).map ψ.op).left ⊆ _
  rw [Set.range_subset_iff, Ideal.map_eq_top_iff_forall_comap_notMem_zeroLocus]
  rfl

/-! ### Open immersions -/

/-- Morphisms over `S` into the source of an open immersion `f : Y ⟶ X` are the morphisms into `X`
landing in its image. -/
@[expose] noncomputable def _root_.AlgebraicGeometry.Scheme.overHomEquivOfIsOpenImmersion
    {S : Scheme.{u}} {T Y X : Over S} (f : Y ⟶ X) [IsOpenImmersion f.left] :
    (T ⟶ Y) ≃ { x : T ⟶ X // Set.range x.left ⊆ Set.range f.left } where
  toFun y := ⟨y ≫ f, by
    rw [Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    exact Set.image_subset_range _ _⟩
  invFun x := Over.homMk (IsOpenImmersion.lift f.left x.val.left x.property) (by
    rw [← Over.w f, IsOpenImmersion.lift_fac_assoc]
    exact Over.w x.val)
  left_inv y := by
    ext1
    exact (IsOpenImmersion.lift_uniq f.left _ _ y.left rfl).symm
  right_inv x := Subtype.ext (by
    ext1
    exact IsOpenImmersion.lift_fac _ _ _)

@[reassoc (attr := simp)]
theorem _root_.AlgebraicGeometry.Scheme.overHomEquivOfIsOpenImmersion_symm_comp
    {S : Scheme.{u}} {T Y X : Over S} (f : Y ⟶ X) [IsOpenImmersion f.left]
    (x : { x : T ⟶ X // Set.range x.left ⊆ Set.range f.left }) :
    (Scheme.overHomEquivOfIsOpenImmersion f).symm x ≫ f = x.val :=
  congrArg Subtype.val ((Scheme.overHomEquivOfIsOpenImmersion f).apply_symm_apply x)

variable (X) in
/-- The open `U` of `X`, as an LRS-scheme over `Spec R`, with its inclusion into `X`. -/
noncomputable abbrev openOverι (U : X.left.Opens) : Over.mk (U.ι ≫ X.hom) ⟶ X :=
  Over.homMk U.ι

instance (U : X.left.Opens) : IsOpenImmersion (openOverι X U).left :=
  inferInstanceAs (IsOpenImmersion U.ι)

/-- A morphism `f : Y ⟶ X` all of whose points land in an open `U` factors on points through `U`. -/
noncomputable def pointsLiftToOpen {Y : Over (Spec (CommRingCat.of R))} (f : Y ⟶ X)
    (U : X.left.Opens) (h : ∀ (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) (y : ((pointsFunctor R).obj Y).obj A),
      Set.range (y ≫ f).left ⊆ Set.range (openOverι X U).left) :
    (pointsFunctor R).obj Y ⟶ (pointsFunctor R).obj (Over.mk (U.ι ≫ X.hom)) where
  app A := TypeCat.ofHom fun y ↦
    (Scheme.overHomEquivOfIsOpenImmersion (openOverι X U)).symm ⟨y ≫ f, h A y⟩
  naturality A B g := by
    ext y
    apply (Scheme.overHomEquivOfIsOpenImmersion (openOverι X U)).injective
    refine Subtype.ext ?_
    change (Scheme.overHomEquivOfIsOpenImmersion (openOverι X U)).symm
        ⟨((algSpec (CommRingCat.of R)).map g.unop ≫ y) ≫ f, h B _⟩ ≫ openOverι X U =
      ((algSpec (CommRingCat.of R)).map g.unop ≫
        (Scheme.overHomEquivOfIsOpenImmersion (openOverι X U)).symm ⟨y ≫ f, h A y⟩) ≫
          openOverι X U
    rw [Scheme.overHomEquivOfIsOpenImmersion_symm_comp, Category.assoc,
      Scheme.overHomEquivOfIsOpenImmersion_symm_comp]
    exact Category.assoc _ _ _

theorem pointsLiftToOpen_app_comp {Y : Over (Spec (CommRingCat.of R))} (f : Y ⟶ X)
    (U : X.left.Opens) (h) (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) (y : ((pointsFunctor R).obj Y).obj A) :
    (pointsLiftToOpen f U h).app A y ≫ openOverι X U = y ≫ f :=
  Scheme.overHomEquivOfIsOpenImmersion_symm_comp _ _

/-- If the points of `f : Y ⟶ X` factor bijectively through an open `U`, then `f` is an open
immersion: by full faithfulness of the points functor, `Y` is isomorphic to `U` over `X`. -/
theorem isOpenImmersion_of_isIso_pointsLiftToOpen {Y : Over (Spec (CommRingCat.of R))}
    (f : Y ⟶ X) (U : X.left.Opens) (h) [IsIso (pointsLiftToOpen f U h)] :
    IsOpenImmersion f.left := by
  let m := (fullyFaithfulPointsFunctor R).preimage (pointsLiftToOpen f U h)
  have : IsIso ((pointsFunctor R).map m) := by
    rw [Functor.FullyFaithful.map_preimage]
    infer_instance
  have : IsIso m := (fullyFaithfulPointsFunctor R).isIso_of_isIso_map m
  have hm : m ≫ openOverι X U = f := (fullyFaithfulPointsFunctor R).map_injective (by
    rw [Functor.map_comp, Functor.FullyFaithful.map_preimage]
    ext A y
    exact pointsLiftToOpen_app_comp f U h A y)
  have : IsIso m.left := (Over.forget _).map_isIso m
  rw [← hm]
  exact inferInstanceAs (IsOpenImmersion (m.left ≫ U.ι))

/-- **Open immersions in terms of points.** A morphism `f : Y ⟶ X` of LRS-schemes over `Spec R` is
an open immersion iff its map of points functors is, up to isomorphism of its source, the
inclusion of an open subfunctor. -/
theorem isOpenImmersion_iff_pointsFunctor {Y : Over (Spec (CommRingCat.of R))} (f : Y ⟶ X) :
    IsOpenImmersion f.left ↔
      ∃ G : Subfunctor ((pointsFunctor R).obj X), IsOpenSubfunctor G ∧
        ∃ e : (pointsFunctor R).obj Y ≅ G.toFunctor, (pointsFunctor R).map f = e.hom ≫ G.ι := by
  constructor
  · intro _
    refine ⟨openPoints X f.left.opensRange, isOpenSubfunctor_openPoints _,
      NatIso.ofComponents (fun A ↦ Equiv.toIso (Scheme.overHomEquivOfIsOpenImmersion f)) ?_, ?_⟩
    · intro A B φ
      ext y
      exact Subtype.ext (Category.assoc _ _ _)
    · ext A y
      rfl
  · rintro ⟨G, hG, e, he⟩
    -- The points of `f` factor bijectively through the open `U` cut out by `G`.
    let U := openSubfunctorOpens hG
    have hpt (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) (y : ((pointsFunctor R).obj Y).obj A) :
        ((pointsFunctor R).map f).app A y = G.ι.app A (e.hom.app A y) := by
      rw [he]; rfl
    have hmem (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) (y : ((pointsFunctor R).obj Y).obj A) :
        Set.range (y ≫ f).left ⊆ Set.range (openOverι X U).left := by
      have h : ((pointsFunctor R).map f).app A y ∈ (openPoints X U).obj A := by
        rw [openPoints_openSubfunctorOpens hG, hpt]
        exact (e.hom.app A y).property
      exact h.trans (Scheme.Opens.range_ι U).ge
    have : IsIso (pointsLiftToOpen f U hmem) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro A
      rw [isIso_iff_bijective]
      refine ⟨fun y y' hyy ↦ ?_, fun z ↦ ?_⟩
      · have h := congrArg (· ≫ openOverι X U) hyy
        simp only [pointsLiftToOpen_app_comp] at h
        change ((pointsFunctor R).map f).app A y = ((pointsFunctor R).map f).app A y' at h
        rw [hpt, hpt] at h
        exact (isIso_iff_bijective (e.hom.app A)).1 inferInstance |>.1 (Subtype.val_injective h)
      · have hz : z ≫ openOverι X U ∈ G.obj A := by
          rw [← openPoints_openSubfunctorOpens hG]
          exact ((Scheme.overHomEquivOfIsOpenImmersion (openOverι X U)) z).property.trans
            (Scheme.Opens.range_ι U).le
        refine ⟨e.inv.app A ⟨z ≫ openOverι X U, hz⟩,
          (Scheme.overHomEquivOfIsOpenImmersion (openOverι X U)).injective (Subtype.ext ?_)⟩
        change (pointsLiftToOpen f U hmem).app A _ ≫ openOverι X U = z ≫ openOverι X U
        rw [pointsLiftToOpen_app_comp]
        change ((pointsFunctor R).map f).app A _ = _
        rw [hpt, Iso.inv_hom_id_app_apply]
        rfl
    exact isOpenImmersion_of_isIso_pointsLiftToOpen f U hmem

/-! ### Open covers -/

/-- The restriction of a point `x : Spec A ⟶ X` along `φ : A ⟶ B` lands in `U` iff `x` sends the
pullbacks of all primes of `B` into `U`. -/
theorem map_mem_openPoints_iff (U : X.left.Opens) {A B : CommAlgCat.{u} R}
    (x : ((pointsFunctor R).obj X).obj (op (op A))) (φ : A ⟶ B) :
    ((pointsFunctor R).obj X).map φ.op.op x ∈ (openPoints X U).obj _ ↔
      ∀ q : PrimeSpectrum B, (show Spec (CommRingCat.of A) ⟶ X.left from x.left)
        (PrimeSpectrum.comap φ.hom.toRingHom q) ∈ U :=
  Set.range_subset_iff

/-- If a family of opens `U i` covers `X`, the corresponding open subfunctors are Zariski-jointly
surjective. -/
theorem jointlySurjectiveZariski_openPoints_of_iSup_eq_top {ι : Type*} {U : ι → X.left.Opens}
    (hU : iSup U = ⊤) : JointlySurjectiveZariski fun i ↦ openPoints X (U i) := by
  rw [jointlySurjectiveZariski_iff]
  intro A x
  let g : Spec (CommRingCat.of A) ⟶ X.left := x.left
  obtain ⟨s, hsT, hs⟩ := (Ideal.span_eq_top_iff_finite _).1
    (PrimeSpectrum.span_setOf_basicOpen_subset_eq_top
    (V := fun i ↦ ((g ⁻¹ᵁ U i : Set (Spec (CommRingCat.of A))) : Set (PrimeSpectrum A)))
    (fun i ↦ (g ⁻¹ᵁ U i).isOpen)
    (Set.iUnion_eq_univ_iff.2 fun q ↦ by
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
        (show g q ∈ iSup U by rw [hU]; trivial)
      exact ⟨i, hi⟩))
  refine ⟨_, fun k ↦ (s.equivFin.symm k : A), ?_, fun k ↦ ?_⟩
  · rw [← hs]
    congr 1
    ext a
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (s.equivFin.symm k).property,
      fun ha ↦ ⟨s.equivFin ⟨a, ha⟩, by simp⟩⟩
  · obtain ⟨i, hi⟩ := hsT (s.equivFin.symm k).property
    refine ⟨i, (map_mem_openPoints_iff _ x _).2 fun q ↦
      hi (show _ ∈ PrimeSpectrum.basicOpen _ from fun hq ↦ ?_)⟩
    -- The image of `a` in `A[1/a]` is a unit, so it lies in no prime.
    change (principalLocalizationMap A (s.equivFin.symm k : A)).hom
      (s.equivFin.symm k : A) ∈ q.asIdeal at hq
    rw [principalLocalizationMap_hom_apply] at hq
    exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hq
      (IsLocalization.Away.algebraMap_isUnit (s.equivFin.symm k : A)))

/-- If the open subfunctors of a family of opens `U i` are Zariski-jointly surjective, the `U i`
cover `X`. -/
theorem iSup_eq_top_of_jointlySurjectiveZariski_openPoints {ι : Type*} {U : ι → X.left.Opens}
    (h : JointlySurjectiveZariski fun i ↦ openPoints X (U i)) : iSup U = ⊤ := by
  rw [jointlySurjectiveZariski_iff] at h
  rw [eq_top_iff]
  intro x _
  obtain ⟨n, f, hf, hk⟩ := h _ (residuePoint X x)
  -- Over the residue field some `f k` is nonzero, and `Spec κ(x)[1/f k]` is nonempty.
  obtain ⟨k, hk0⟩ : ∃ k, f k ≠ 0 := by
    by_contra! h0
    have : Ideal.span (Set.range f) = ⊥ := by
      rw [Ideal.span_eq_bot]
      rintro _ ⟨k, rfl⟩
      exact h0 k
    exact bot_ne_top (this.symm.trans hf)
  obtain ⟨i, hi⟩ := hk k
  have hmem : IsLocalRing.closedPoint (residueFieldAlg X x) ∈ Set.range
      (PrimeSpectrum.comap (algebraMap (residueFieldAlg X x) (Localization.Away (f k)))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (f k)) (f k),
      SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    change f k ∉ IsLocalRing.maximalIdeal _
    rw [IsLocalRing.maximalIdeal_eq_bot]
    exact hk0
  obtain ⟨q, -⟩ := hmem
  have hq := (map_mem_openPoints_iff _ _ _).1 hi q
  change X.left.fromSpecResidueField x _ ∈ U i at hq
  refine TopologicalSpace.Opens.mem_iSup.2 ⟨i, ?_⟩
  convert hq using 1
  exact (Scheme.fromSpecResidueField_apply x _).symm

/-- **Open covers in terms of points.** A family of opens `U i` covers `X` iff the corresponding
open subfunctors are Zariski-jointly surjective: every point `x ∈ X(A)` lands in some `U i` after
restriction to each member of a principal localization cover of `A`. -/
theorem iSup_eq_top_iff_jointlySurjectiveZariski {ι : Type*} (U : ι → X.left.Opens) :
    iSup U = ⊤ ↔ JointlySurjectiveZariski fun i ↦ openPoints X (U i) :=
  ⟨jointlySurjectiveZariski_openPoints_of_iSup_eq_top,
    iSup_eq_top_of_jointlySurjectiveZariski_openPoints⟩

end TauCeti.CommAlgCat
