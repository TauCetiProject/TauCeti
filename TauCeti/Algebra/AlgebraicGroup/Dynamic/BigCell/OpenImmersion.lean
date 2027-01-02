/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.FormallyEtale
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Points
public import TauCeti.AlgebraicGeometry.GroupScheme.Translation
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SchemePoints
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.AlgebraicGeometry.AffineScheme.OpenImmersion
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# The dynamic big cell is open

Let `λ` be a cocharacter of a smooth affine group `G` over a commutative ring. Multiplication
`U_G(λ) × P_G(-λ) → G` is an open immersion. The Levi decomposition `P_G(-λ) = U_G(-λ) ⋊ Z_G(λ)`
turns it, after inversion, into the open immersion `U_G(-λ) × Z_G(λ) × U_G(λ) → G`. Its image is
the dynamic big cell. Replacing `λ` by `-λ` exchanges the roles of the two unipotent factors.
Connectedness of `G` is not needed; for connected `G` over a field the cell is dense.

The factors of a product are unique over every value algebra, so multiplication is a monomorphism,
over any base ring (`BialgHom.mono_specMap_bigCellCoordinateMap`). For a formally smooth group it is
formally étale, also over any base ring (`BialgHom.formallyEtale_bigCellCoordinateMap`). If the
group is smooth, then the dynamic subgroups are smooth and finitely
presented, so multiplication is finitely presented. A finitely presented and formally étale morphism
is étale, and an étale monomorphism is an open immersion.

## Main results

* `BialgHom.isOpenImmersion_specMap_bigCellCoordinateMap`: multiplication `U_G(λ) × P_G(-λ) → G`
  is an open immersion for a smooth affine group over a commutative ring.
* `BialgHom.exists_forall_isUnit_exists_unipotent_mul_parabolic_eq`: the cell contains a principal
  open neighbourhood of each of its points. A point of `G` with values in any algebra that lies in
  this neighbourhood is a product of a point of `U_G(λ)` and a point of `P_G(-λ)`.
  `BialgHom.exists_forall_isUnit_exists_unipotent_mul_parabolic_eq_of_mem` is the version for a
  point `u q` of the cell with values in a nontrivial ring.
* `BialgHom.isOpenImmersion_specMap_parabolicBigCellCoordinateMap`: so is multiplication
  `P_G(-λ) × U_G(λ) → G`, whose coordinate morphism is defined in
  `TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell`.
* `BialgHom.isOpenImmersion_specMap_tripleBigCellCoordinateMap`: so is multiplication
  `U_G(-λ) × Z_G(λ) × U_G(λ) → G`, whose coordinate morphism is also defined there.
* `BialgHom.exists_comp_specMap_tripleBigCellCoordinateMap_leftTranslation_eq_iff`: a point of `G`
  factors through the translate of the last map by a rational point `g` exactly when it is a product
  `g v z u`.
* `BialgHom.isDominant_specMap_tripleBigCellCoordinateMap`: for a smooth connected affine group over
  a field, the map `U_G(-λ) × Z_G(λ) × U_G(λ) → G` is dominant.
* `BialgHom.eq_bot_of_le_leviDefiningHopfIdeal_of_le_unipotentDefiningHopfIdeal`: hence a closed
  subgroup of such a group that contains `Z_G(λ)`, `U_G(λ)` and `U_G(-λ)` is the whole group.

## References

* B. Conrad, O. Gabber and G. Prasad, *Pseudo-reductive Groups*, Proposition 2.1.8.
-/

public section

open scoped TensorProduct
open AlgebraicGeometry CategoryTheory WithConv

universe u v w

namespace BialgHom

open TauCeti TauCeti.Cocharacter TauCeti.AlgebraicGeometry

/-! ### Multiplication is an open immersion -/

variable {R : Type v} {H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
variable (l : H →ₐc[R] LaurentPolynomial R)

/-- **Multiplication `U_G(λ) × P_G(-λ) → G` is étale** for a smooth affine group over a
commutative ring. -/
theorem etale_bigCellCoordinateMap [Algebra.Smooth R H] :
    l.bigCellCoordinateMap.toRingHom.Etale := by
  have : Algebra.Smooth R ((H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[R]
      (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal)) := .comp R
    (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) _
  have hfp : l.bigCellCoordinateMap.toRingHom.FinitePresentation := by
    refine RingHom.FinitePresentation.of_comp_finiteType (algebraMap R H) ?_ ?_
    · rw [AlgHom.toRingHom_eq_coe, l.bigCellCoordinateMap.comp_algebraMap]
      exact RingHom.finitePresentation_algebraMap.mpr inferInstance
    · exact RingHom.finiteType_algebraMap.mpr inferInstance
  -- The tensor product is also an `H`-algebra through its left factor, so the algebra structure
  -- given by the coordinate map is passed explicitly.
  exact @Algebra.Etale.mk _ _ _ _ l.bigCellCoordinateMap.toRingHom.toAlgebra
    l.formallyEtale_bigCellCoordinateMap hfp

/-- **The dynamic big cell is open.** For a cocharacter `λ` of a smooth affine group `G` over a
commutative ring, multiplication `U_G(λ) × P_G(-λ) → G` is an open immersion. -/
theorem isOpenImmersion_specMap_bigCellCoordinateMap [Algebra.Smooth R H] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom l.bigCellCoordinateMap.toRingHom)) := by
  have : Etale (Spec.map (CommRingCat.ofHom l.bigCellCoordinateMap.toRingHom)) :=
    HasRingHomProperty.Spec_iff.mpr l.etale_bigCellCoordinateMap
  have := l.mono_specMap_bigCellCoordinateMap
  exact .of_flat_of_mono _

/-- **Principal open subsets of the big cell.** Let `P` be a prime of the coordinate ring of
`U_G(λ) × P_G(-λ)`, for a smooth affine group `G`. There is a function `f` on `G` that does not
vanish at the image of `P`, such that every point `x` of `G`, with values in any algebra, at which
`f` is invertible is a product of a point of `U_G(λ)` and a point of `P_G(-λ)`. -/
theorem exists_forall_isUnit_exists_unipotent_mul_parabolic_eq [Algebra.Smooth R H]
    (P : Ideal ((H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[R]
      (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal))) [P.IsPrime] :
    ∃ f : H, l.bigCellCoordinateMap f ∉ P ∧ ∀ {A : Type w} [CommRing A] [Algebra R A]
      (x : WithConv (H →ₐ[R] A)), IsUnit (x.ofConv f) →
        ∃ u ∈ unipotent A l, ∃ q ∈ parabolic A l.oppositeCocharacter, u * q = x := by
  have := l.isOpenImmersion_specMap_bigCellCoordinateMap
  obtain ⟨f, hf, ψ, hψ⟩ :=
    l.bigCellCoordinateMap.toRingHom.exists_comp_eq_algebraMap_away_of_isOpenImmersion P
  refine ⟨f, by simpa using hf, fun {A} _ _ x hx ↦ ?_⟩
  -- The point factors through the localization at `f`, and so through the cell.
  let c : Localization.Away f →+* A :=
    IsLocalization.Away.lift f (g := x.ofConv.toRingHom) (by simpa using hx)
  have hc (h : H) : c (ψ (l.bigCellCoordinateMap h)) = x.ofConv h := by
    simpa [c] using congrArg c (DFunLike.congr_fun hψ h)
  let e : _ →ₐ[R] A := { c.comp ψ with
    commutes' r := by simpa using hc (algebraMap R H r) }
  exact l.exists_comp_bigCellCoordinateMap_eq_iff.mp ⟨e, AlgHom.ext hc⟩

/-- **Principal open neighbourhoods in the big cell.** Let `u ∈ U_G(λ)(B)` and `q ∈ P_G(-λ)(B)` for
a smooth affine group `G` and a nontrivial algebra `B`. There is a function `f` on `G` with
`f(u q) ≠ 0`, such that every point `x` of `G`, with values in any algebra, at which `f` is
invertible is a product of a point of `U_G(λ)` and a point of `P_G(-λ)`. -/
theorem exists_forall_isUnit_exists_unipotent_mul_parabolic_eq_of_mem [Algebra.Smooth R H]
    {B : Type*} [CommRing B] [Nontrivial B] [Algebra R B] {u q : WithConv (H →ₐ[R] B)}
    (hu : u ∈ unipotent B l) (hq : q ∈ parabolic B l.oppositeCocharacter) :
    ∃ f : H, (u * q).ofConv f ≠ 0 ∧ ∀ {A : Type w} [CommRing A] [Algebra R A]
      (x : WithConv (H →ₐ[R] A)), IsUnit (x.ofConv f) →
        ∃ u ∈ unipotent A l, ∃ q ∈ parabolic A l.oppositeCocharacter, u * q = x := by
  obtain ⟨d, hd⟩ := (l.exists_comp_bigCellCoordinateMap_eq_iff (g := (u * q).ofConv)).mpr
    ⟨u, hu, q, hq, toConv_ofConv _⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  obtain ⟨f, hf, hcell⟩ :=
    l.exists_forall_isUnit_exists_unipotent_mul_parabolic_eq (m.comap d.toRingHom)
  refine ⟨f, fun h0 ↦ hf ?_, hcell⟩
  have h1 : d (l.bigCellCoordinateMap f) = 0 := by simpa [← hd] using h0
  exact Ideal.mem_comap.mpr (h1 ▸ m.zero_mem)

/-- **The dynamic big cell is open**, with the parabolic factor first: multiplication
`P_G(-λ) × U_G(λ) → G` is an open immersion for a smooth affine group over a commutative ring. -/
theorem isOpenImmersion_specMap_parabolicBigCellCoordinateMap [Algebra.Smooth R H] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom l.parabolicBigCellCoordinateMap.toRingHom)) := by
  let s : CommRingCat.of H ≅ CommRingCat.of H :=
    (HopfAlgebra.antipodeAlgEquiv (R := R) (A := H)).toRingEquiv.toCommRingCatIso
  have h : CommRingCat.ofHom l.parabolicBigCellCoordinateMap.toRingHom =
      s.hom ≫ CommRingCat.ofHom l.bigCellCoordinateMap.toRingHom ≫
        l.bigCellInversionAlgEquiv.toRingEquiv.toCommRingCatIso.hom := by
    ext x
    simp only [s, CommRingCat.hom_comp, RingEquiv.toCommRingCatIso_hom, CommRingCat.hom_ofHom,
      RingHom.comp_apply, AlgEquiv.toRingEquiv_toRingHom, RingHom.coe_coe, AlgHom.toRingHom_eq_coe,
      HopfAlgebra.antipodeAlgEquiv_apply]
    exact (l.bigCellInversionAlgEquiv_bigCellCoordinateMap_antipode x).symm
  have := l.isOpenImmersion_specMap_bigCellCoordinateMap
  rw [h, Spec.map_comp, Spec.map_comp]
  infer_instance

/-! ### The three factors -/

/-- **The open cell of a cocharacter.** For a cocharacter `λ` of a smooth affine group `G` over a
commutative ring, multiplication `U_G(-λ) × Z_G(λ) × U_G(λ) → G` is an open immersion. -/
theorem isOpenImmersion_specMap_tripleBigCellCoordinateMap [Algebra.Smooth R H] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (S := l.TripleBigCellRing)
      l.tripleBigCellCoordinateMap.toRingHom)) := by
  have h : CommRingCat.ofHom (S := l.TripleBigCellRing) l.tripleBigCellCoordinateMap.toRingHom =
      CommRingCat.ofHom l.parabolicBigCellCoordinateMap.toRingHom ≫
        l.tripleBigCellAlgEquiv.toRingEquiv.toCommRingCatIso.hom := by
    ext x
    simp only [CommRingCat.hom_comp, RingEquiv.toCommRingCatIso_hom, CommRingCat.hom_ofHom,
      RingHom.comp_apply, AlgEquiv.toRingEquiv_toRingHom, RingHom.coe_coe, AlgHom.toRingHom_eq_coe]
    exact (l.tripleBigCellAlgEquiv_parabolicBigCellCoordinateMap x).symm
  have := l.isOpenImmersion_specMap_parabolicBigCellCoordinateMap
  rw [h, Spec.map_comp]
  infer_instance

/-- For a cocharacter `λ` of a smooth affine group `G` over a commutative ring, multiplication
`U_G(-λ) × Z_G(λ) × U_G(λ) → G` is étale. -/
theorem etale_tripleBigCellCoordinateMap [Algebra.Smooth R H] :
    @RingHom.Etale H l.TripleBigCellRing _ _ l.tripleBigCellCoordinateMap.toRingHom := by
  have := l.isOpenImmersion_specMap_tripleBigCellCoordinateMap
  have h : Etale (Spec.map (CommRingCat.ofHom (S := l.TripleBigCellRing)
      l.tripleBigCellCoordinateMap.toRingHom)) :=
    inferInstance
  simpa only [CommRingCat.hom_ofHom] using (HasRingHomProperty.Spec_iff (P := @Etale)).mp h

/-- A homomorphism of `R`-algebras `x` factors through another one `φ` exactly when the morphism of
spectra `Spec x` factors through `Spec φ`. -/
private theorem exists_comp_specMap_eq_iff {R A B K : Type u} [CommRing R] [CommRing A]
    [CommRing B] [CommRing K] [Algebra R A] [Algebra R B] [Algebra R K] (φ : A →ₐ[R] B)
    (x : A →ₐ[R] K) :
    (∃ q : Spec (.of K) ⟶ Spec (.of B), q ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) =
      Spec.map (CommRingCat.ofHom x.toRingHom)) ↔ ∃ f : B →ₐ[R] K, f.comp φ = x := by
  constructor
  · rintro ⟨q, hq⟩
    -- The morphism `q` is over `Spec R`, because `Spec φ` and `Spec x` are.
    have hφ := (Spec.homEquivAlgHom.symm φ).property
    have hx := (Spec.homEquivAlgHom.symm x).property
    rw [Spec.homEquivAlgHom_symm_apply_val] at hφ hx
    obtain ⟨f, rfl⟩ := exists_algHom_SpecMap_eq q (by rw [← hφ, ← hx, ← hq, Category.assoc])
    rw [← Spec.map_comp, Spec.map_inj] at hq
    exact ⟨f, AlgHom.ext (ConcreteCategory.congr_hom hq)⟩
  · rintro ⟨f, rfl⟩
    exact ⟨Spec.map (CommRingCat.ofHom f.toRingHom), by
      simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.toRingHom_eq_coe,
        AlgHom.comp_toRingHom]⟩

open MonoidalCategory CartesianMonoidalCategory in
open scoped CategoryTheory.MonObj in
/-- **The points of a translate of the big cell.** Let `g` be a rational point of `G`. A point `y`
of `G` with values in a commutative `R`-algebra factors through the big cell
`U_G(-λ) × Z_G(λ) × U_G(λ) → G` followed by left translation by `g` exactly when it is a product
`g v z u` with `v ∈ U_G(-λ)`, `z ∈ Z_G(λ)` and `u ∈ U_G(λ)`. -/
theorem exists_comp_specMap_tripleBigCellCoordinateMap_leftTranslation_eq_iff
    {R H K : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing K] [Algebra R K]
    (l : H →ₐc[R] LaurentPolynomial R) (g : WithConv (H →ₐ[R] R)) (y : WithConv (H →ₐ[R] K)) :
    (∃ q : Spec (.of K) ⟶ Spec (.of l.TripleBigCellRing),
      q ≫ Spec.map (CommRingCat.ofHom (S := l.TripleBigCellRing)
          l.tripleBigCellCoordinateMap.toRingHom) ≫
        (leftTranslation (G := (Spec (.of H)).asOver (Spec (.of R)))
          g.toGroupSection).hom.left = (Spec.mapMulEquiv y).left) ↔
      ∃ v ∈ unipotent K l.oppositeCocharacter, ∃ z ∈ levi K l, ∃ u ∈ unipotent K l,
        AlgHom.mapValue (Algebra.ofId R K) g * (v * z * u) = y := by
  -- The section `g` restricts to the spectrum point of the image of `g` in `G(K)`.
  have hg : toUnit ((Spec (.of K)).asOver (Spec (.of R))) ≫ g.toGroupSection =
      Spec.mapMulEquiv (AlgHom.mapValue (Algebra.ofId R K) g) := by
    rw [← CommHopfAlgCat.specMap_comp_mapMulEquiv, ← toUnit_comp_toGroupSection_eq_mapMulEquiv,
      comp_toUnit_assoc]
  obtain ⟨x, hx⟩ : ∃ x : H →ₐ[R] K, x = ((AlgHom.mapValue (Algebra.ofId R K) g)⁻¹ * y).ofConv :=
    ⟨_, rfl⟩
  -- The scheme underlying `(Spec A).asOver (Spec R)` is `Spec A` by definition.
  refine (exists_comp_leftTranslation_hom_left_eq_iff _ _ (Spec.mapMulEquiv y)).trans ?_
  rw [hg, ← map_inv, ← map_mul, CommHopfAlgCat.mapMulEquiv_left, ← hx]
  refine (exists_comp_specMap_eq_iff _ x).trans
    (l.exists_comp_tripleBigCellCoordinateMap_eq_iff.trans ?_)
  simp only [hx, toConv_ofConv, eq_inv_mul_iff_mul_eq]

section Field

variable {k : Type v} {H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
variable (l : H →ₐc[k] LaurentPolynomial k)

/-- For a smooth connected affine group `G` over a field, the open cell
`U_G(-λ) × Z_G(λ) × U_G(λ)` is dense in `G`. -/
theorem isDominant_specMap_tripleBigCellCoordinateMap [Algebra.Smooth k H]
    [ConnectedSpace (PrimeSpectrum H)] :
    IsDominant (Spec.map (CommRingCat.ofHom (S := l.TripleBigCellRing)
      l.tripleBigCellCoordinateMap.toRingHom)) := by
  have := l.isOpenImmersion_specMap_tripleBigCellCoordinateMap
  have : Nontrivial (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) := Bialgebra.nontrivial k
  have : Nontrivial (H ⧸ (leviDefiningHopfIdeal l).toIdeal) := Bialgebra.nontrivial k
  have : Nontrivial (H ⧸ l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal) :=
    Bialgebra.nontrivial k
  have : Nonempty (Spec (CommRingCat.of l.TripleBigCellRing)) :=
    inferInstanceAs (Nonempty (PrimeSpectrum l.TripleBigCellRing))
  have : IrreducibleSpace (Spec (CommRingCat.of H)) :=
    (geometricallyConnectedCommHopfAlgProperty.of_connectedSpace k
      (_root_.CommHopfAlgCat.of k H)).irreducibleSpace k _
  infer_instance

/-- For a smooth connected affine group `G` over a field, a function on `G` is determined by its
pullback along multiplication `U_G(-λ) × Z_G(λ) × U_G(λ) → G`. -/
theorem tripleBigCellCoordinateMap_injective [Algebra.Smooth k H]
    [ConnectedSpace (PrimeSpectrum H)] : Function.Injective l.tripleBigCellCoordinateMap := by
  have : IsReduced H := isReduced_of_smooth k H
  exact (RingHom.denseRange_comap_iff_injective _).mp
    l.isDominant_specMap_tripleBigCellCoordinateMap.denseRange

/-- **The factors of the big cell generate the group.** A closed subgroup of a smooth connected
affine group `G` over a field that contains `Z_G(λ)`, `U_G(λ)` and `U_G(-λ)` is equal to `G`. In
the order on Hopf ideals, `I ≤ J` says that the subgroup cut out by `I` contains the one cut out
by `J`. -/
theorem eq_bot_of_le_leviDefiningHopfIdeal_of_le_unipotentDefiningHopfIdeal [Algebra.Smooth k H]
    [ConnectedSpace (PrimeSpectrum H)] {I : HopfIdeal k H} (hz : I ≤ leviDefiningHopfIdeal l)
    (hu : I ≤ l.unipotentDefiningHopfIdeal)
    (hv : I ≤ l.oppositeCocharacter.unipotentDefiningHopfIdeal) : I = ⊥ := by
  -- The multiplication map is a point of `G` over the coordinate ring of the big cell. It is the
  -- product of three points of the subgroup cut out by `I`.
  have key := l.toConv_comp_tripleBigCellCoordinateMap (A := l.TripleBigCellRing) (.id k _)
  rw [AlgHom.id_comp] at key
  have hmem {J : HopfIdeal k H} (hJ : I ≤ J) (f : H ⧸ J.toIdeal →ₐ[k] l.TripleBigCellRing) :
      toConv (f.comp (Ideal.Quotient.mkₐ k J.toIdeal)) ∈
        CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H) I
          (CommAlgCat.of k l.TripleBigCellRing) :=
    CommHopfAlgCat.mem_quotientPointsSubgroup_of_le (.of k H) hJ (.of k l.TripleBigCellRing)
      (CommHopfAlgCat.toConv_comp_mkₐ_mem_quotientPointsSubgroup (.of k H) J
        (.of k l.TripleBigCellRing) f)
  have hprod : toConv l.tripleBigCellCoordinateMap ∈
      CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H) I
        (CommAlgCat.of k l.TripleBigCellRing) := by
    rw [key]
    exact mul_mem (mul_mem (hmem hv _) (hmem hz _)) (hmem hu _)
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hprod
  exact eq_bot_iff.mpr fun x hx ↦ HopfIdeal.mem_bot.mpr <|
    l.tripleBigCellCoordinateMap_injective ((hprod x hx).trans (map_zero _).symm)

end Field

end BialgHom
