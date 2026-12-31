/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Composition
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.ResidueField
public import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
public import TauCeti.AlgebraicGeometry.Over.Opens
public import TauCeti.RingTheory.Spectrum.Prime.BasicOpenCover
public import TauCeti.RingTheory.Spectrum.Prime.RingHom

/-!
# Opens of an LRS-scheme are open subfunctors of its points functor

For an LRS-scheme `X` over `Spec R`, an open `U` of `X` gives the subfunctor of the points functor
of `X` of the points `Spec A ⟶ X` that land in `U`. This file shows that it is an open subfunctor
in the native sense of `TauCeti.FunctorOfPoints.IsOpenSubfunctor`, and that `U ↦ (points in U)` is
an order isomorphism from the opens of `X` to the open subfunctors of the points functor. It then
characterizes open immersions and open covers through points. These are comparison results: the
native definitions do not depend on them, though some native results do, such as the restriction
of étale charts in `TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.EtaleChart.Intersection`.

The inverse sends an open subfunctor `G` to the set of points of `X` whose canonical point
`Spec κ(x) ⟶ X` lies in `G`. Membership in `G` of a point with values in a field depends only on
the underlying point of `X`, since every such point factors through a residue field and membership
is invariant under field maps (`TauCeti.FunctorOfPoints.IsOpenSubfunctor.map_mem_iff_of_field`).
A point `x ∈ X(A)` lies in `G` iff its restrictions to all residue fields of `A` do
(`TauCeti.FunctorOfPoints.mem_iff_forall_map_toPrimeResidueField_mem`).

## Main declarations

* `TauCeti.CommAlgCat.mem_range_pointsFunctor_map_iff`: a point of `X` comes from a point of `Y`
  along `f : Y ⟶ X` iff its scheme map factors through `f`.
* `TauCeti.CommAlgCat.pointOfHom`: a morphism of schemes `g : Spec B ⟶ X` as a point of `X`, for the
  `R`-algebra structure on `B` given by `g`; by `TauCeti.CommAlgCat.exists_map_pointOfHom_eq` the
  points of `X` whose scheme map factors through `g` are its restrictions.
* `TauCeti.CommAlgCat.openPoints`: the subfunctor of points landing in an open `U`, an open
  subfunctor by `TauCeti.CommAlgCat.isOpenSubfunctor_openPoints`.
* `TauCeti.FunctorOfPoints.IsOpenSubfunctor.opens`: the open of `X` cut out by an open subfunctor,
  with `TauCeti.CommAlgCat.openPoints_opens` and `TauCeti.CommAlgCat.opens_openPoints`.
* `TauCeti.CommAlgCat.opensEquivOpenSubfunctor`: opens of `X` are the open subfunctors of the
  points functor of `X`.
* `TauCeti.CommAlgCat.isOpenImmersion_iff_pointsFunctor`: a morphism over `Spec R` is an open
  immersion iff its map of points functors is, up to isomorphism of the source, the inclusion of an
  open subfunctor.
* `TauCeti.CommAlgCat.isOpenImmersion_pointsFunctor_map`: an open immersion over `Spec R` gives an
  open immersion of points functors, with range the points landing in its image
  (`TauCeti.CommAlgCat.range_pointsFunctor_map`); conversely
  (`TauCeti.CommAlgCat.isOpenImmersion_iff_isOpenImmersion_pointsFunctor_map`).
* `CommAlgCat.Hom.etale_of_isOpenImmersion_yoneda_map`: a map `f : A ⟶ B` of `R`-algebras is
  étale if `h_B ⟶ h_A` is an open immersion of presheaves.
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

open _root_.CommAlgCat TauCeti.FunctorOfPoints TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {X : Over (Spec (CommRingCat.of R))}

/-- The underlying morphism of schemes `Spec A ⟶ X` of a point of `X` with values in `A`. -/
noncomputable abbrev pointHom {A : CommAlgCat.{u} R}
    (x : ((pointsFunctor R).obj X).obj (op (op A))) :
    Spec (CommRingCat.of A) ⟶ X.left :=
  x.left

/-- Restricting a point along `φ : A ⟶ B` precomposes its scheme map with `Spec φ`. -/
@[simp]
theorem pointHom_map {A B : CommAlgCat.{u} R} (x : ((pointsFunctor R).obj X).obj (op (op A)))
    (φ : A ⟶ B) :
    pointHom (((pointsFunctor R).obj X).map φ.op.op x) =
      Spec.map (CommRingCat.ofHom φ.hom.toRingHom) ≫ pointHom x :=
  (rfl)

/-- A point `x` of `X` with values in `A` comes from a point of `Y` along `f : Y ⟶ X` iff its scheme
map `Spec A ⟶ X` factors through `f`; the factorization is then a map over `Spec R`. -/
theorem mem_range_pointsFunctor_map_iff {Y : Over (Spec (CommRingCat.of R))} (f : Y ⟶ X)
    {A : CommAlgCat.{u} R} (x : ((pointsFunctor R).obj X).obj (op (op A))) :
    x ∈ (Subfunctor.range ((pointsFunctor R).map f)).obj _ ↔
      ∃ g : Spec (CommRingCat.of A) ⟶ Y.left, g ≫ f.left = pointHom x := by
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨pointHom y, congrArg pointHom hy⟩, fun ⟨g, hg⟩ ↦ ?_⟩
  have h : g ≫ Y.hom = pointHom x ≫ X.hom := by rw [← Over.w f, reassoc_of% hg]
  exact ⟨Over.homMk g (h.trans (Over.w x)), Over.OverMorphism.ext hg⟩

/-! ### Points given by morphisms of schemes -/

/-- The `R`-algebra structure on a ring `B` given by a morphism `g : Spec B ⟶ X`, through
`Spec B ⟶ X ⟶ Spec R`. -/
noncomputable abbrev homAlgebra {B : CommRingCat.{u}} (g : Spec B ⟶ X.left) : Algebra R B :=
  (Spec.preimage (g ≫ X.hom)).hom.toAlgebra

/-- The source ring `B` of a morphism `g : Spec B ⟶ X`, as an `R`-algebra. -/
noncomputable abbrev homAlg {B : CommRingCat.{u}} (g : Spec B ⟶ X.left) : CommAlgCat.{u} R :=
  letI := homAlgebra g
  CommAlgCat.of R B

/-- A morphism of schemes `g : Spec B ⟶ X` as a point of `X`, where `B` is an `R`-algebra through
`Spec B ⟶ X ⟶ Spec R`. -/
noncomputable def pointOfHom {B : CommRingCat.{u}} (g : Spec B ⟶ X.left) :
    ((pointsFunctor R).obj X).obj (op (op (homAlg g))) :=
  Over.homMk g (Spec.map_preimage _).symm

@[simp]
theorem pointHom_pointOfHom {B : CommRingCat.{u}} (g : Spec B ⟶ X.left) :
    pointHom (pointOfHom g) = g :=
  (rfl)

/-- A point `Spec A ⟶ Spec B ⟶ X` given by a ring map `ψ : B ⟶ A` is the restriction along `ψ` of
the point `g : Spec B ⟶ X`, and `ψ` is a map of `R`-algebras. -/
theorem exists_map_pointOfHom_eq {B : CommRingCat.{u}} (g : Spec B ⟶ X.left)
    {A : CommAlgCat.{u} R} (y : ((pointsFunctor R).obj X).obj (op (op A))) (ψ : B ⟶ .of A)
    (hψ : Spec.map ψ ≫ g = pointHom y) :
    ∃ φ : homAlg g ⟶ A, (∀ b : B, φ.hom b = ψ.hom b) ∧
      ((pointsFunctor R).obj X).map φ.op.op (pointOfHom g) = y := by
  let _ := homAlgebra g
  have halg : Spec.map (CommRingCat.ofHom (algebraMap R B)) = g ≫ X.hom := Spec.map_preimage _
  have hR : CommRingCat.ofHom (algebraMap R B) ≫ ψ =
      CommRingCat.ofHom (algebraMap R A) := Spec.map_injective <| by
    rw [Spec.map_comp, halg, reassoc_of% hψ]
    exact Over.w y
  let φ : homAlg g ⟶ A := ofHom { ψ.hom with commutes' := fun r ↦ congr($(hR).hom r) }
  have hφ (b : B) : φ.hom b = ψ.hom b := by simp [φ]
  have hφψ : CommRingCat.ofHom φ.hom.toRingHom = ψ := CommRingCat.hom_ext (RingHom.ext hφ)
  exact ⟨φ, hφ, Over.OverMorphism.ext <| (pointHom_map _ φ).trans <| by
    rw [hφψ, pointHom_pointOfHom, hψ]⟩

/-! ### Residue-field points -/

variable (X) in
/-- The `R`-algebra structure on the residue field `κ(x)` of a point `x` of an LRS-scheme `X` over
`Spec R`, through the structure morphism `Spec κ(x) ⟶ X ⟶ Spec R`. -/
noncomputable abbrev residueFieldAlgebra (x : X.left) : Algebra R (X.left.residueField x) :=
  homAlgebra (X.left.fromSpecResidueField x)

variable (X) in
/-- The residue field `κ(x)` of a point `x` of `X`, as an `R`-algebra. -/
noncomputable abbrev residueFieldAlg (x : X.left) : CommAlgCat.{u} R :=
  homAlg (X.left.fromSpecResidueField x)

variable (X) in
/-- The canonical point `Spec κ(x) ⟶ X` over `Spec R` of a point `x` of `X`. -/
noncomputable def residuePoint (x : X.left) :
    ((pointsFunctor R).obj X).obj (op (op (residueFieldAlg X x))) :=
  pointOfHom (X.left.fromSpecResidueField x)

@[simp]
theorem pointHom_residuePoint (x : X.left) :
    pointHom (residuePoint X x) = X.left.fromSpecResidueField x :=
  pointHom_pointOfHom _

/-- The underlying point of `X` of a point `Spec K ⟶ X` with values in a field `K`. -/
noncomputable abbrev fieldPointImage {K : Type u} [Field K] [Algebra R K]
    (y : ((pointsFunctor R).obj X).obj (op (op (CommAlgCat.of R K)))) : X.left :=
  pointHom y (IsLocalRing.closedPoint K)

/-- **Field-valued points factor through residue fields.** A point `y : Spec K ⟶ X` over
`Spec R`, for a field `K`, is the restriction of the residue-field point of `x = fieldPointImage y`
along an `R`-algebra map `κ(x) ⟶ K`. -/
theorem exists_map_residuePoint_eq {K : Type u} [Field K] [Algebra R K]
    (y : ((pointsFunctor R).obj X).obj (op (op (CommAlgCat.of R K)))) :
    ∃ φ : residueFieldAlg X (fieldPointImage y) ⟶ CommAlgCat.of R K,
      ((pointsFunctor R).obj X).map φ.op.op (residuePoint X _) = y := by
  obtain ⟨φ, -, hφ⟩ := exists_map_pointOfHom_eq _ y
    (X.left.descResidueField (Scheme.stalkClosedPointTo (pointHom y)))
    (Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K X.left (pointHom y))
  exact ⟨φ, by rw [residuePoint, hφ]⟩

/-- **Membership of field-valued points depends only on their image.** For an open subfunctor `G`
of the points functor of `X`, a point `y : Spec K ⟶ X` with values in a field lies in `G` iff the
residue-field point of its image does. -/
theorem mem_iff_residuePoint_mem {G : Subfunctor ((pointsFunctor R).obj X)}
    (hG : IsOpenSubfunctor G) {K : Type u} [Field K] [Algebra R K]
    (y : ((pointsFunctor R).obj X).obj (op (op (CommAlgCat.of R K)))) :
    y ∈ G.obj _ ↔ residuePoint X (fieldPointImage y) ∈ G.obj _ := by
  obtain ⟨φ, hφ⟩ := exists_map_residuePoint_eq y
  have : Nontrivial (CommAlgCat.of R K) := inferInstanceAs (Nontrivial K)
  have h := hG.map_mem_iff_of_field (Field.toIsField (X.left.residueField (fieldPointImage y)))
    (residuePoint X (fieldPointImage y)) φ
  rwa [hφ] at h

/-! ### Restriction to residue fields of the test algebra -/

/-- The restriction of a point `x : Spec A ⟶ X` to the residue field `κ(p)` lies over the point
`x(p)` of `X`. -/
theorem fieldPointImage_map_toPrimeResidueField {A : CommAlgCat.{u} R}
    (x : ((pointsFunctor R).obj X).obj (op (op A))) (p : PrimeSpectrum A) :
    fieldPointImage (((pointsFunctor R).obj X).map (toPrimeResidueField p).op.op x) =
      pointHom x p := by
  dsimp only [fieldPointImage]
  rw [pointHom_map]
  refine congrArg (pointHom x) (PrimeSpectrum.ext ?_)
  -- `rw [Spec.map_apply]` fails here: the closed point is typed as a point of `PrimeSpectrum`, not
  -- of `Spec`, so the goal is not type correct at reducible transparency.
  refine (congrArg PrimeSpectrum.asIdeal
    (Spec.map_apply (S := CommRingCat.of p.asIdeal.ResidueField) _
      (IsLocalRing.closedPoint p.asIdeal.ResidueField))).trans ?_
  simp only [PrimeSpectrum.comap_asIdeal, IsLocalRing.closedPoint, IsLocalRing.maximalIdeal_eq_bot,
    CommRingCat.hom_ofHom]
  exact (RingHom.ker_eq_comap_bot _).symm.trans (Ideal.ker_algebraMap_residueField p.asIdeal)

/-! ### The open subfunctor of an open -/

variable (X) in
/-- The subfunctor of the points functor of `X` of the points `Spec A ⟶ X` landing in an open
`U` of `X`. -/
def openPoints (U : X.left.Opens) : Subfunctor ((pointsFunctor R).obj X) where
  obj _ := {x | Set.range x.left ⊆ U}
  map φ x hx :=
    (Scheme.Hom.range_comp_subset_range ((algSpec (CommRingCat.of R)).map φ.unop).left x.left).trans
      hx

@[simp]
theorem mem_openPoints_iff (U : X.left.Opens) {A : CommAlgCat.{u} R}
    (x : ((pointsFunctor R).obj X).obj (op (op A))) :
    x ∈ (openPoints X U).obj _ ↔ Set.range (pointHom x) ⊆ U :=
  Iff.rfl

/-- A point `x` lies in `openPoints X U` iff all its values `x(p)` lie in `U`. -/
theorem mem_openPoints_iff_forall (U : X.left.Opens) {A : CommAlgCat.{u} R}
    (x : ((pointsFunctor R).obj X).obj (op (op A))) :
    x ∈ (openPoints X U).obj _ ↔ ∀ p : PrimeSpectrum A, pointHom x p ∈ U :=
  Set.range_subset_iff

/-- The restriction of a point `x : Spec A ⟶ X` along `φ : A ⟶ B` lands in `U` iff `x` sends the
pullbacks of all primes of `B` into `U`. -/
theorem map_mem_openPoints_iff (U : X.left.Opens) {A B : CommAlgCat.{u} R}
    (x : ((pointsFunctor R).obj X).obj (op (op A))) (φ : A ⟶ B) :
    ((pointsFunctor R).obj X).map φ.op.op x ∈ (openPoints X U).obj _ ↔
      ∀ q : PrimeSpectrum B, pointHom x (PrimeSpectrum.comap (φ.hom : A →+* B) q) ∈ U := by
  rw [mem_openPoints_iff, Set.range_subset_iff]
  simp only [pointHom_map, Scheme.Hom.comp_apply, Spec.map_apply, CommRingCat.hom_ofHom,
    AlgHom.toRingHom_eq_coe, SetLike.mem_coe]
  -- The points of `Spec B` are the primes of `B`.
  exact Iff.rfl

/-- **The points landing in an open form an open subfunctor.** For a point `x : Spec A ⟶ X`, the
preimage of `U` is the complement of `V(I)` for an ideal `I` of `A`, and the restriction of `x`
along `φ : A ⟶ B` lands in `U` iff `I` generates the unit ideal of `B`. -/
theorem isOpenSubfunctor_openPoints (U : X.left.Opens) : IsOpenSubfunctor (openPoints X U) := by
  rw [isOpenSubfunctor_iff]
  intro A x
  let V : Set (PrimeSpectrum A) := (pointHom x ⁻¹ᵁ U : Set (Spec (CommRingCat.of A)))
  obtain ⟨s, hs⟩ := (PrimeSpectrum.isOpen_iff V).1 (pointHom x ⁻¹ᵁ U).isOpen
  refine ⟨Ideal.span s, fun B φ ↦ ?_⟩
  rw [map_mem_openPoints_iff, Ideal.map_eq_top_iff_forall_comap_notMem_zeroLocus,
    PrimeSpectrum.zeroLocus_span, ← hs]
  refine forall_congr' fun q ↦ ?_
  rw [Set.notMem_compl_iff]
  exact (Scheme.Hom.mem_preimage _).symm

/-- The residue-field point of `x` lands in `U` iff `x ∈ U`. -/
theorem residuePoint_mem_openPoints_iff (U : X.left.Opens) (x : X.left) :
    residuePoint X x ∈ (openPoints X U).obj _ ↔ x ∈ U := by
  rw [mem_openPoints_iff, pointHom_residuePoint, Scheme.range_fromSpecResidueField,
    Set.singleton_subset_iff, SetLike.mem_coe]

/-- `U ↦ openPoints X U` preserves and reflects the order. -/
@[simp]
theorem openPoints_le_openPoints_iff {U V : X.left.Opens} :
    openPoints X U ≤ openPoints X V ↔ U ≤ V := by
  refine ⟨fun h x hx ↦ ?_, fun h A x hx ↦ (mem_openPoints_iff V x).2
    (((mem_openPoints_iff U x).1 hx).trans h)⟩
  rw [← residuePoint_mem_openPoints_iff] at hx ⊢
  exact h _ hx

/-! ### The open of an open subfunctor -/

/-- The set of points of `X` whose residue-field point lies in a subfunctor `G` of the points
functor of `X`. -/
def residuePointSet (G : Subfunctor ((pointsFunctor R).obj X)) : Set X.left :=
  {x | residuePoint X x ∈ G.obj _}

@[simp]
theorem mem_residuePointSet_iff {G : Subfunctor ((pointsFunctor R).obj X)} {x : X.left} :
    x ∈ residuePointSet G ↔ residuePoint X x ∈ G.obj _ :=
  Iff.rfl

/-- A point `x ∈ X(A)` lies in an open subfunctor `G` iff all its values `x(p)` lie in
`residuePointSet G`. -/
theorem mem_iff_forall_mem_residuePointSet {G : Subfunctor ((pointsFunctor R).obj X)}
    (hG : IsOpenSubfunctor G) {A : CommAlgCat.{u} R}
    (x : ((pointsFunctor R).obj X).obj (op (op A))) :
    x ∈ G.obj _ ↔ ∀ p : PrimeSpectrum A, pointHom x p ∈ residuePointSet G := by
  rw [mem_iff_forall_map_toPrimeResidueField_mem hG]
  refine forall_congr' fun p ↦ ?_
  rw [mem_iff_residuePoint_mem hG, fieldPointImage_map_toPrimeResidueField, mem_residuePointSet_iff]

/-- **The set cut out by an open subfunctor is open.** Its preimage in an affine chart `Spec B` of
`X` is the complement of `V(I)`, for the ideal `I` cutting out the open subfunctor at the chart. -/
theorem isOpen_residuePointSet {G : Subfunctor ((pointsFunctor R).obj X)}
    (hG : IsOpenSubfunctor G) : IsOpen (residuePointSet G) := by
  refine isOpen_iff_forall_mem_open.2 fun x hx ↦ ?_
  let 𝒰 := X.left.affineOpenCover
  let i := 𝒰.idx x
  let f := 𝒰.f i
  -- The chart as a point of `X` with values in the `R`-algebra `B = 𝒰.X i`.
  let _ := homAlgebra f
  let w : ((pointsFunctor R).obj X).obj (op (op (CommAlgCat.of R (𝒰.X i)))) := pointOfHom f
  obtain ⟨I, hI⟩ := (isOpenSubfunctor_iff G).1 hG _ w
  have hpre : pointHom w ⁻¹' residuePointSet G =
      ((PrimeSpectrum.zeroLocus (I : Set (𝒰.X i)))ᶜ : Set (PrimeSpectrum (𝒰.X i))) := by
    refine Set.ext fun (q : PrimeSpectrum (CommAlgCat.of R (𝒰.X i))) ↦ ?_
    have h := (mem_iff_residuePoint_mem hG (((pointsFunctor R).obj X).map
      (toPrimeResidueField q).op.op w)).symm
    rw [fieldPointImage_map_toPrimeResidueField, ← mem_residuePointSet_iff, hI] at h
    exact h.trans (map_toPrimeResidueField_eq_top_iff I q)
  obtain ⟨q, hq⟩ := 𝒰.covers x
  refine ⟨f '' (pointHom w ⁻¹' residuePointSet G), Set.image_preimage_subset _ _,
    f.isOpenEmbedding.isOpenMap _ ?_, ⟨q, (congrArg (· ∈ residuePointSet G) hq).mpr hx, hq⟩⟩
  rw [hpre]
  exact (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl

/-- The open of `X` cut out by an open subfunctor of its points functor. -/
def _root_.TauCeti.FunctorOfPoints.IsOpenSubfunctor.opens
    {G : Subfunctor ((pointsFunctor R).obj X)} (hG : IsOpenSubfunctor G) : X.left.Opens :=
  ⟨residuePointSet G, isOpen_residuePointSet hG⟩

@[simp]
theorem _root_.TauCeti.FunctorOfPoints.IsOpenSubfunctor.mem_opens_iff
    {G : Subfunctor ((pointsFunctor R).obj X)} (hG : IsOpenSubfunctor G) {x : X.left} :
    x ∈ hG.opens ↔ residuePoint X x ∈ G.obj _ :=
  Iff.rfl

/-- An open subfunctor is the subfunctor of points landing in the open it cuts out. -/
@[simp]
theorem openPoints_opens {G : Subfunctor ((pointsFunctor R).obj X)} (hG : IsOpenSubfunctor G) :
    openPoints X hG.opens = G := by
  ext ⟨⟨A⟩⟩ x
  rw [mem_openPoints_iff_forall, mem_iff_forall_mem_residuePointSet hG]
  simp only [IsOpenSubfunctor.mem_opens_iff, mem_residuePointSet_iff]

/-- The open cut out by `openPoints X U` is `U` itself. -/
@[simp]
theorem opens_openPoints (U : X.left.Opens) :
    (isOpenSubfunctor_openPoints U).opens = U :=
  SetLike.ext fun x ↦
    (IsOpenSubfunctor.mem_opens_iff _).trans (residuePoint_mem_openPoints_iff U x)

variable (X) in
/-- **Opens are open subfunctors.** The opens `U` of an LRS-scheme `X` over `Spec R` correspond
to the open subfunctors of its points functor, by `U ↦ (x ↦ x lands in U)`, as an order
isomorphism. -/
noncomputable def opensEquivOpenSubfunctor :
    X.left.Opens ≃o {G : Subfunctor ((pointsFunctor R).obj X) // IsOpenSubfunctor G} where
  toFun U := ⟨openPoints X U, isOpenSubfunctor_openPoints U⟩
  invFun G := G.property.opens
  left_inv := opens_openPoints
  right_inv G := Subtype.ext (openPoints_opens G.property)
  map_rel_iff' := openPoints_le_openPoints_iff

@[simp]
theorem opensEquivOpenSubfunctor_apply_coe (U : X.left.Opens) :
    (opensEquivOpenSubfunctor X U : Subfunctor ((pointsFunctor R).obj X)) = openPoints X U :=
  (rfl)

@[simp]
theorem opensEquivOpenSubfunctor_symm_apply
    (G : {G : Subfunctor ((pointsFunctor R).obj X) // IsOpenSubfunctor G}) :
    (opensEquivOpenSubfunctor X).symm G = G.property.opens :=
  (rfl)

/-! ### The affine case -/

/-- The open of `Spec A` complementary to the zero locus of an ideal `I`. -/
def zeroLocusComplOpens (A : CommAlgCat.{u} R) (I : Ideal A) :
    ((algSpec (CommRingCat.of R)).obj (op A)).left.Opens :=
  ⟨(PrimeSpectrum.zeroLocus (I : Set A))ᶜ, (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩

@[simp]
theorem mem_zeroLocusComplOpens_iff (A : CommAlgCat.{u} R) (I : Ideal A) (p : PrimeSpectrum A) :
    p ∈ zeroLocusComplOpens A I ↔ ¬ (I : Set A) ⊆ p.asIdeal :=
  Iff.rfl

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
  -- Unfold membership of the point `Spec ψ`; `mem_openPoints_iff` does not rewrite, since
  -- `(algSpec R).map ψ.op` is a point of `Spec A` only after unfolding the points functor.
  change Ideal.map ψ.hom.toRingHom I = ⊤ ↔
    Set.range ((algSpec (CommRingCat.of R)).map ψ.op).left ⊆ _
  rw [Set.range_subset_iff, Ideal.map_eq_top_iff_forall_comap_notMem_zeroLocus]
  refine forall_congr' fun (q : PrimeSpectrum B) ↦ ?_
  rw [algSpec_map_left]
  -- As in `fieldPointImage_map_toPrimeResidueField`, `Spec.map_apply` is applied by `Iff.trans`
  -- rather than `rw`, since `q` is typed as a point of `PrimeSpectrum B`.
  refine Iff.trans ?_
    (congrArg (· ∈ zeroLocusComplOpens A I)
      (Spec.map_apply (S := CommRingCat.of B) _ q)).symm.to_iff
  -- The ring map underlying `ψ` under `commAlgCatEquivUnder` is `ψ`, which identifies the two
  -- sides only up to unfolding, so `mem_zeroLocusComplOpens_iff` is applied by `exact`.
  exact (mem_zeroLocusComplOpens_iff A I _).symm

/-! ### Open immersions -/

/-- A morphism `f : Y ⟶ X` all of whose points land in an open `U` factors on points through `U`. -/
private noncomputable def pointsLiftToOpen {Y : Over (Spec (CommRingCat.of R))} (f : Y ⟶ X)
    (U : X.left.Opens) (h : ∀ (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) (y : ((pointsFunctor R).obj Y).obj A),
      Set.range (y ≫ f).left ⊆ Set.range (Scheme.overOpensι X U).left) :
    (pointsFunctor R).obj Y ⟶ (pointsFunctor R).obj (Scheme.overOpens X U) where
  app A := TypeCat.ofHom fun y ↦
    (overHomEquivOfIsOpenImmersion (Scheme.overOpensι X U)).symm ⟨y ≫ f, h A y⟩
  naturality A B g := by
    ext y
    refine (cancel_mono (Scheme.overOpensι X U)).1 ?_
    -- Unfold both sides to composites in `Over (Spec R)`: the values of the points functor are
    -- hom types only up to unfolding, so `pointsFunctor_obj_map_apply` does not rewrite here.
    change (overHomEquivOfIsOpenImmersion (Scheme.overOpensι X U)).symm
        ⟨((algSpec (CommRingCat.of R)).map g.unop ≫ y) ≫ f, h B _⟩ ≫ Scheme.overOpensι X U =
      ((algSpec (CommRingCat.of R)).map g.unop ≫
        (overHomEquivOfIsOpenImmersion (Scheme.overOpensι X U)).symm ⟨y ≫ f, h A y⟩) ≫
          Scheme.overOpensι X U
    rw [overHomEquivOfIsOpenImmersion_symm_comp, Category.assoc,
      overHomEquivOfIsOpenImmersion_symm_comp]
    exact Category.assoc _ _ _

private theorem pointsLiftToOpen_app_comp {Y : Over (Spec (CommRingCat.of R))} (f : Y ⟶ X)
    (U : X.left.Opens) (h) (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) (y : ((pointsFunctor R).obj Y).obj A) :
    (pointsLiftToOpen f U h).app A y ≫ Scheme.overOpensι X U = y ≫ f :=
  overHomEquivOfIsOpenImmersion_symm_comp _ _

/-- If the points of `f : Y ⟶ X` factor bijectively through an open `U`, then `f` is an open
immersion. -/
private theorem isOpenImmersion_of_isIso_pointsLiftToOpen {Y : Over (Spec (CommRingCat.of R))}
    (f : Y ⟶ X) (U : X.left.Opens) (h) [IsIso (pointsLiftToOpen f U h)] :
    IsOpenImmersion f.left := by
  let m := (fullyFaithfulPointsFunctor R).preimage (pointsLiftToOpen f U h)
  have : IsIso ((pointsFunctor R).map m) := by
    rw [Functor.FullyFaithful.map_preimage]
    infer_instance
  have : IsIso m := (fullyFaithfulPointsFunctor R).isIso_of_isIso_map m
  have hm : m ≫ Scheme.overOpensι X U = f := (fullyFaithfulPointsFunctor R).map_injective (by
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
      NatIso.ofComponents (fun A ↦ Equiv.toIso (overHomEquivOfIsOpenImmersion f)) ?_, ?_⟩
    · intro A B φ
      ext y
      exact Subtype.ext <| (overHomEquivOfIsOpenImmersion_apply_coe f _).trans <|
        (Category.assoc ((algSpec (CommRingCat.of R)).map φ.unop) y f).trans <|
          congrArg _ (overHomEquivOfIsOpenImmersion_apply_coe f y).symm
    · ext A y
      exact (overHomEquivOfIsOpenImmersion_apply_coe f y).symm
  · rintro ⟨G, hG, e, he⟩
    -- The points of `f` factor bijectively through the open `U` cut out by `G`.
    let U := hG.opens
    have hpt (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) (y : ((pointsFunctor R).obj Y).obj A) :
        ((pointsFunctor R).map f).app A y = G.ι.app A (e.hom.app A y) := by
      rw [he, NatTrans.comp_app, ConcreteCategory.comp_apply]
    have hmem (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) (y : ((pointsFunctor R).obj Y).obj A) :
        Set.range (y ≫ f).left ⊆ Set.range (Scheme.overOpensι X U).left := by
      have h : ((pointsFunctor R).map f).app A y ∈ (openPoints X U).obj A := by
        rw [openPoints_opens hG, hpt]
        exact (e.hom.app A y).property
      exact h.trans (Scheme.Opens.range_ι U).ge
    have : IsIso (pointsLiftToOpen f U hmem) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro A
      rw [isIso_iff_bijective]
      refine ⟨fun y y' hyy ↦ ?_, fun z ↦ ?_⟩
      · have h := congrArg (· ≫ Scheme.overOpensι X U) hyy
        simp only [pointsLiftToOpen_app_comp] at h
        -- Fold `y ≫ f` back to `(pointsFunctor R).map f` applied to `y`: rewriting with
        -- `pointsFunctor_map_app_apply` fails, `y` being a hom only up to unfolding.
        change ((pointsFunctor R).map f).app A y = ((pointsFunctor R).map f).app A y' at h
        rw [hpt, hpt] at h
        exact (isIso_iff_bijective (e.hom.app A)).1 inferInstance |>.1 (Subtype.val_injective h)
      · have hz : z ≫ Scheme.overOpensι X U ∈ G.obj A := by
          rw [← openPoints_opens hG]
          exact (Scheme.Hom.range_comp_subset_range z.left _).trans (Scheme.Opens.range_ι U).le
        refine ⟨e.inv.app A ⟨z ≫ Scheme.overOpensι X U, hz⟩,
          (cancel_mono (Scheme.overOpensι X U)).1 ?_⟩
        rw [pointsLiftToOpen_app_comp]
        -- Fold `_ ≫ f` back to `(pointsFunctor R).map f`, as in the injectivity half.
        change ((pointsFunctor R).map f).app A _ = _
        rw [hpt, Iso.inv_hom_id_app_apply, Subfunctor.ι_app, TypeCat.ofHom_apply]
    exact isOpenImmersion_of_isIso_pointsLiftToOpen f U hmem

/-! ### Open covers -/


/-- An open immersion of schemes over `Spec R` gives an open immersion of points functors. -/
theorem isOpenImmersion_pointsFunctor_map {Y : Over (Spec (CommRingCat.of R))} (f : Y ⟶ X)
    [IsOpenImmersion f.left] :
    FunctorOfPoints.IsOpenImmersion ((pointsFunctor R).map f) := by
  obtain ⟨G, hG, e, he⟩ := (isOpenImmersion_iff_pointsFunctor f).1 inferInstance
  rw [he]
  exact (FunctorOfPoints.IsOpenImmersion.of_isIso e.hom).comp hG.isOpenImmersion_ι

/-- The points of `X` coming from an open immersion `f : Y ⟶ X` over `Spec R` are those landing in
the image of `f`. -/
@[simp]
theorem range_pointsFunctor_map {Y : Over (Spec (CommRingCat.of R))} (f : Y ⟶ X)
    [IsOpenImmersion f.left] :
    Subfunctor.range ((pointsFunctor R).map f) = openPoints X f.left.opensRange := by
  ext ⟨⟨A⟩⟩ x
  rw [mem_openPoints_iff, Scheme.Hom.coe_opensRange]
  -- A point `x` over `Spec R` lifts along `f` iff its image lies in the image of `f`.
  refine ⟨fun ⟨y, hy⟩ ↦ hy ▸ Scheme.Hom.range_comp_subset_range y.left f.left, fun hx ↦
    ⟨(overHomEquivOfIsOpenImmersion f).symm ⟨x, hx⟩, overHomEquivOfIsOpenImmersion_symm_comp f _⟩⟩

/-- A morphism `f` of LRS-schemes over `Spec R` is an open immersion iff its map of points functors
is an open immersion of presheaves. -/
theorem isOpenImmersion_iff_isOpenImmersion_pointsFunctor_map {Y : Over (Spec (CommRingCat.of R))}
    (f : Y ⟶ X) :
    IsOpenImmersion f.left ↔ FunctorOfPoints.IsOpenImmersion ((pointsFunctor R).map f) := by
  refine ⟨fun _ ↦ isOpenImmersion_pointsFunctor_map f, fun h ↦ ?_⟩
  have := h.mono
  exact (isOpenImmersion_iff_pointsFunctor f).2 ⟨_, h.isOpenSubfunctor_range,
    asIso (Subfunctor.toRange _), (Subfunctor.toRange_ι _).symm⟩

/-- An affine-valued point gives an open immersion of schemes exactly when its Yoneda map is
an open immersion of presheaves. -/
theorem isOpenImmersion_pointHom_iff {A : CommAlgCat.{u} R}
    (x : ((pointsFunctor R).obj X).obj (op (op A))) :
    IsOpenImmersion (pointHom x) ↔ FunctorOfPoints.IsOpenImmersion (yonedaEquiv.symm x) := by
  let j : (algSpec (CommRingCat.of R)).obj (op A) ⟶ X := x
  let e := (pointsFunctorAlgSpecIso R).app (op A)
  have he : e.inv ≫ (pointsFunctor R).map j = yonedaEquiv.symm x := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_apply,
      show e.inv = (pointsFunctorAlgSpecIso R).inv.app (op A) from Iso.app_inv _ _,
      pointsFunctorAlgSpecIso_inv_app_app_apply]
    have hid : (algSpec (CommRingCat.of R)).map (𝟙 (op A)) ≫ j = j := by
      rw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact (pointsFunctor_map_app_apply j (op (op A)) _).trans hid
  refine (isOpenImmersion_iff_isOpenImmersion_pointsFunctor_map j).trans ?_
  constructor
  · intro h
    rw [← he]
    exact (FunctorOfPoints.IsOpenImmersion.of_isIso e.inv).comp h
  · intro h
    rw [← e.hom_inv_id_assoc ((pointsFunctor R).map j), he]
    exact (FunctorOfPoints.IsOpenImmersion.of_isIso e.hom).comp h

/-- A map `f : A ⟶ B` of `R`-algebras is étale if the induced map `h_B ⟶ h_A` of functors of
points is an open immersion of presheaves: `Spec B ⟶ Spec A` is then an open immersion of schemes
(`TauCeti.CommAlgCat.isOpenImmersion_iff_isOpenImmersion_pointsFunctor_map`), and open immersions
are étale. -/
theorem _root_.CommAlgCat.Hom.etale_of_isOpenImmersion_yoneda_map {A B : CommAlgCat.{u} R}
    (f : A ⟶ B) (hf : FunctorOfPoints.IsOpenImmersion (yoneda.map f.op)) :
    f.hom.toRingHom.Etale := by
  have h : (pointsFunctor R).map ((algSpec (CommRingCat.of R)).map f.op) =
      (pointsFunctorAlgSpecIso R).hom.app (op B) ≫ yoneda.map f.op ≫
        (pointsFunctorAlgSpecIso R).inv.app (op A) :=
    (NatIso.naturality_2 (pointsFunctorAlgSpecIso R) f.op).symm
  have hSpec := (isOpenImmersion_iff_isOpenImmersion_pointsFunctor_map _).2
    (h ▸ (FunctorOfPoints.IsOpenImmersion.of_isIso _).comp (hf.comp (.of_isIso _)))
  rw [algSpec_map_left] at hSpec
  -- `algSpec_map_left` leaves the ring map as `(commAlgCatEquivUnder _).functor.map f`, which
  -- unfolds to `f` itself, so `Spec_iff` applies.
  have : AlgebraicGeometry.Etale (Spec.map ((commAlgCatEquivUnder (CommRingCat.of R)).functor.map
      f.op.unop).right) := inferInstance
  exact (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)).1 this

/-- If a family of opens `U i` covers `X`, the corresponding open subfunctors are Zariski-jointly
surjective. -/
theorem jointlySurjectiveZariski_openPoints_of_iSup_eq_top {ι : Type*} {U : ι → X.left.Opens}
    (hU : iSup U = ⊤) : JointlySurjectiveZariski fun i ↦ openPoints X (U i) := by
  rw [jointlySurjectiveZariski_iff]
  intro A x
  obtain ⟨s, hsT, hs⟩ := (Ideal.span_eq_top_iff_finite _).1
    (PrimeSpectrum.span_setOf_basicOpen_subset_eq_top
    (V := fun i ↦ ((pointHom x ⁻¹ᵁ U i : Set (Spec (CommRingCat.of A))) : Set (PrimeSpectrum A)))
    (fun i ↦ (pointHom x ⁻¹ᵁ U i).isOpen)
    (Set.iUnion_eq_univ_iff.2 fun q ↦ by
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
        (show pointHom x q ∈ iSup U by rw [hU]; trivial)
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
    -- `hi` asks for the contracted prime in the basic open `D(a)`, that is `a ∉ q`.
    -- The image of `a` in `A[1/a]` is a unit, so it lies in no prime.
    rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, RingHom.coe_coe,
      principalLocalizationMap_hom_apply] at hq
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
    simpa [IsLocalRing.closedPoint, IsLocalRing.maximalIdeal_eq_bot] using hk0
  obtain ⟨q, -⟩ := hmem
  have hq := (map_mem_openPoints_iff _ _ _).1 hi q
  rw [pointHom_residuePoint] at hq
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
