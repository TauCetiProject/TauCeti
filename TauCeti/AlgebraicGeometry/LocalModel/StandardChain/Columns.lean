/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Basic
public import TauCeti.RingTheory.Grassmannian.Columns
import TauCeti.RingTheory.Grassmannian.Chart.Locus

/-!
# Points of the standard chain incidence scheme given by columns

Let `O` be a commutative ring, `π ∈ O`, `a : Fin r → Fin h`, and let `A` be an `O`-algebra. A point
over `A` of the incidence scheme `TauCeti.AlgebraicGeometry.standardChainScheme O π q a` is a
family of points `F_i` of the Grassmannian of `A^h`, with quotients of rank `q`. If `F_i` is the
kernel of the map `A^h → A^q` with columns `U i k`, `k : Fin h`, then compatibility with the `i`th
transition says that the columns `D_i(k) U i k`, where `D_i` is the diagonal of the transition, are
the images of the columns `U (i + 1) k` under a square matrix. This file constructs the point of the
incidence scheme given by such a family of columns. Over a local ring every point is of this form.

In quotient rank one the columns have one entry, and the points are given by rows `U i : Fin h → A`
with `D_i(k) U i k = c_i U (i + 1) k` for scalars `c_i`.

## Main definitions

* `TauCeti.AlgebraicGeometry.standardChainSchemeHomOfColumns π U hU hc`: the point given by the
  columns `U`.
* `TauCeti.AlgebraicGeometry.standardChainSchemeHomOfRows π U hU hc`: in quotient rank one, the
  point given by the rows `U`.

## Main results

* `TauCeti.AlgebraicGeometry.map_standardChainTransition_ofColumns_le_iff`: compatibility with a
  transition in terms of columns.
* `TauCeti.AlgebraicGeometry.standardChainSchemeHomOfColumns_left_π`: the `i`th projection of the
  point given by the columns `U` is the point of the Grassmannian with columns `U i`.
* `TauCeti.AlgebraicGeometry.standardChainSchemeHomOfColumns_eq_iff`: two families of columns give
  the same point exactly when they differ by invertible matrices.
* `TauCeti.AlgebraicGeometry.exists_standardChainSchemeHomOfColumns_eq`: over a local ring, every
  point is given by columns.
* `TauCeti.AlgebraicGeometry.SpecMap_comp_standardChainSchemeHomOfColumns_left`: base change applies
  the ring map to the columns.
* `TauCeti.AlgebraicGeometry.standardChainSchemeHomOfRows_eq_iff`,
  `TauCeti.AlgebraicGeometry.exists_standardChainSchemeHomOfRows_eq`,
  `TauCeti.AlgebraicGeometry.SpecMap_comp_standardChainSchemeHomOfRows_left`: the same for rows.
* `TauCeti.AlgebraicGeometry.range_standardChainSchemeHomOfRows_left_π_subset_iff`,
  `TauCeti.AlgebraicGeometry.exists_standardChainSchemeHomOfRows_eq_of_range_subset`: in quotient
  rank one, the points lying over given charts of the Grassmannians are those given by rows with
  units, or equivalently with ones, at the corresponding entries.
* `TauCeti.AlgebraicGeometry.standardChainSchemeHomOfRows_left_π_apply_mem_iff`: the same for the
  image of a single point of `Spec A`.
-/

public section

universe u

open CategoryTheory _root_.AlgebraicGeometry TensorProduct Matrix
open Module.Grassmannian (chartι ofColumns toSchemeHom)

namespace TauCeti.AlgebraicGeometry

variable {h r q : ℕ} {O A : Type u} [CommRing O] [CommRing A] [Algebra O A] (π : O)
  {a : Fin r → Fin h}

/-- The `i`th transition carries the point with columns `V` into the point with columns `U` exactly
when the rescaled columns `U` are the images of the columns `V` under a square matrix. -/
theorem map_standardChainTransition_ofColumns_le_iff (i : Fin r) {U V : Fin h → Fin q → A}
    (hU : Submodule.span A (Set.range U) = ⊤) (hV : Submodule.span A (Set.range V) = ⊤) :
    (ofColumns O V hV).toSubmodule.map ((standardChainTransition O π a i).baseChange A) ≤
        (ofColumns O U hU).toSubmodule ↔
      ∃ C : Matrix (Fin q) (Fin q) A, ∀ k,
        algebraMap O A (standardChainDiag π a i k) • U k = C *ᵥ V k := by
  have (k : Fin h) : standardChainTransition O π a i (Pi.single k 1) =
      standardChainDiag π a i k • Pi.single k 1 := by
    ext l
    rcases eq_or_ne l k with rfl | hl <;> simp [*]
  simp_rw [Module.Grassmannian.map_toSubmodule_ofColumns_le_iff, LinearMap.baseChange_tmul, this,
    TensorProduct.tmul_smul, ← algebraMap_smul A (standardChainDiag π a i _), map_smul,
    Module.Grassmannian.columnMap_tmul_single, one_smul]

/-- The point of the incidence scheme given by columns `U` satisfying the equations of the chain:
its `i`th member is the kernel of the map with columns `U i`. -/
noncomputable def standardChainSchemeHomOfColumns (U : Fin r → Fin h → Fin q → A)
    (hU : ∀ i, Submodule.span A (Set.range (U i)) = ⊤)
    (hc : ∀ i, ∃ C : Matrix (Fin q) (Fin q) A, ∀ k,
      algebraMap O A (standardChainDiag π a i k) • U i k = C *ᵥ U (finRotate r i) k) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap O A))) ⟶ standardChainScheme O π q a :=
  transitionSchemeHomEquiv.symm ⟨fun i ↦ ofColumns O (U i) (hU i), fun i ↦
    (map_standardChainTransition_ofColumns_le_iff π i _ _).2 (hc i)⟩

/-- The `i`th projection of the point given by the columns `U` classifies the point of the
Grassmannian with columns `U i`. -/
@[reassoc (attr := simp)]
theorem standardChainSchemeHomOfColumns_left_π (U : Fin r → Fin h → Fin q → A)
    (hU : ∀ i, Submodule.span A (Set.range (U i)) = ⊤) (hc) (i : Fin r) :
    (standardChainSchemeHomOfColumns π (a := a) U hU hc).left ≫
        transitionSchemeπ O (Fin h → O) (fun _ ↦ q) (finRotate r) id
          (standardChainTransition O π a) i =
      toSchemeHom (ofColumns O (U i) (hU i)) :=
  transitionSchemeHomEquiv_symm_apply_π _ i

/-- Two families of columns give the same point of the incidence scheme exactly when, at every
index, they differ by an invertible matrix. -/
theorem standardChainSchemeHomOfColumns_eq_iff {U V : Fin r → Fin h → Fin q → A}
    {hU : ∀ i, Submodule.span A (Set.range (U i)) = ⊤} {hc}
    {hV : ∀ i, Submodule.span A (Set.range (V i)) = ⊤} {hc'} :
    standardChainSchemeHomOfColumns π (a := a) U hU hc =
        standardChainSchemeHomOfColumns π V hV hc' ↔
      ∀ i, ∃ g : GL (Fin q) A, ∀ k, g.val *ᵥ U i k = V i k := by
  rw [standardChainSchemeHomOfColumns, standardChainSchemeHomOfColumns, Equiv.apply_eq_iff_eq,
    Subtype.mk.injEq, funext_iff]
  exact forall_congr' fun i ↦ Module.Grassmannian.ofColumns_eq_ofColumns_iff

/-- Over a local ring, every point of the incidence scheme is given by columns. -/
theorem exists_standardChainSchemeHomOfColumns_eq [IsLocalRing A]
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap O A))) ⟶ standardChainScheme O π q a) :
    ∃ U hU hc, standardChainSchemeHomOfColumns π (a := a) U hU hc = g := by
  obtain ⟨⟨N, hN⟩, rfl⟩ := transitionSchemeHomEquiv.symm.surjective g
  choose U hU hUN using fun i ↦ Module.Grassmannian.exists_ofColumns_eq (N i)
  obtain rfl : (fun i ↦ ofColumns O (U i) (hU i)) = N := funext hUN
  exact ⟨U, hU, fun i ↦ (map_standardChainTransition_ofColumns_le_iff π i _ _).1 (hN i), rfl⟩

/-- Base change of a point given by columns applies the ring map to the entries. -/
theorem SpecMap_comp_standardChainSchemeHomOfColumns_left {B : Type u} [CommRing B] [Algebra O B]
    (f : A →ₐ[O] B) {U : Fin r → Fin h → Fin q → A}
    {hU : ∀ i, Submodule.span A (Set.range (U i)) = ⊤} {hc} {V : Fin r → Fin h → Fin q → B}
    {hV : ∀ i, Submodule.span B (Set.range (V i)) = ⊤} {hc'}
    (hf : ∀ i k x, f (U i k x) = V i k x) :
    Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫
        (standardChainSchemeHomOfColumns π (a := a) U hU hc).left =
      (standardChainSchemeHomOfColumns π V hV hc').left := by
  obtain rfl : (fun i k ↦ f ∘ U i k) = V := funext₂ fun i k ↦ funext (hf i k)
  refine transitionScheme_hom_ext ?_ fun i ↦ ?_
  · rw [Category.assoc, Over.w, Over.w]
    simp only [Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, f.comp_algebraMap]
  · rw [Category.assoc, standardChainSchemeHomOfColumns_left_π,
      standardChainSchemeHomOfColumns_left_π, ← Module.Grassmannian.map_ofColumns f _ (hU i),
      Module.Grassmannian.toSchemeHom_map]

/-! ### Quotient rank one -/

section Rows

private theorem exists_eq_mulVec_iff {d : Fin h → O} {U V : Fin h → A} :
    (∃ C : Matrix (Fin 1) (Fin 1) A, ∀ k,
        algebraMap O A (d k) • (fun _ ↦ U k) = C *ᵥ fun _ ↦ V k) ↔
      ∃ c : A, ∀ k, algebraMap O A (d k) * U k = c * V k := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C 0 0, fun k ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ⟨Matrix.of fun _ _ ↦ c, fun k ↦ ?_⟩⟩
  · simpa [Matrix.mulVec_apply_eq_sum] using congr_fun (hC k) 0
  · ext
    simp [Matrix.mulVec_apply_eq_sum, hc]

/-- The point of the incidence scheme in quotient rank one given by rows `U` satisfying the
equations of the chain: its `i`th member is the kernel of the linear form with coefficients
`U i`. -/
noncomputable def standardChainSchemeHomOfRows (U : Fin r → Fin h → A)
    (hU : ∀ i, Ideal.span (Set.range (U i)) = ⊤)
    (hc : ∀ i, ∃ c : A, ∀ k,
      algebraMap O A (standardChainDiag π a i k) * U i k = c * U (finRotate r i) k) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap O A))) ⟶ standardChainScheme O π 1 a :=
  standardChainSchemeHomOfColumns π (fun i k _ ↦ U i k)
    (fun i ↦ Submodule.span_range_eq_top_iff_of_unique.2 (hU i))
    (fun i ↦ exists_eq_mulVec_iff.2 (hc i))

/-- The `i`th projection of the point given by the rows `U` classifies the kernel of the linear
form with coefficients `U i`. -/
@[reassoc (attr := simp)]
theorem standardChainSchemeHomOfRows_left_π (U : Fin r → Fin h → A)
    (hU : ∀ i, Ideal.span (Set.range (U i)) = ⊤) (hc) (i : Fin r) :
    (standardChainSchemeHomOfRows π (a := a) U hU hc).left ≫
        transitionSchemeπ O (Fin h → O) (fun _ ↦ 1) (finRotate r) id
          (standardChainTransition O π a) i =
      toSchemeHom (ofColumns O (fun k _ ↦ U i k)
        (Submodule.span_range_eq_top_iff_of_unique.2 (hU i))) :=
  standardChainSchemeHomOfColumns_left_π π _ _ _ i

/-- Two families of rows give the same point of the incidence scheme exactly when, at every index,
they differ by a unit. -/
theorem standardChainSchemeHomOfRows_eq_iff {U V : Fin r → Fin h → A}
    {hU : ∀ i, Ideal.span (Set.range (U i)) = ⊤} {hc}
    {hV : ∀ i, Ideal.span (Set.range (V i)) = ⊤} {hc'} :
    standardChainSchemeHomOfRows π (a := a) U hU hc = standardChainSchemeHomOfRows π V hV hc' ↔
      ∀ i, ∃ u : Aˣ, ∀ k, u * U i k = V i k := by
  rw [standardChainSchemeHomOfRows, standardChainSchemeHomOfRows,
    standardChainSchemeHomOfColumns_eq_iff]
  refine forall_congr' fun i ↦ ⟨fun ⟨g, hg⟩ ↦ ⟨Matrix.GeneralLinearGroup.det g, fun k ↦ ?_⟩,
    fun ⟨u, hu⟩ ↦ ⟨Matrix.GeneralLinearGroup.scalar (Fin 1) u, fun k ↦ ?_⟩⟩
  · simpa [Matrix.mulVec_apply_eq_sum] using congr_fun (hg k) 0
  · ext x
    rw [Subsingleton.elim x 0]
    simp [Matrix.mulVec_apply_eq_sum, hu]

/-- Base change of a point given by rows applies the ring map to the entries. -/
theorem SpecMap_comp_standardChainSchemeHomOfRows_left {B : Type u} [CommRing B] [Algebra O B]
    (f : A →ₐ[O] B) {U : Fin r → Fin h → A} {hU : ∀ i, Ideal.span (Set.range (U i)) = ⊤} {hc}
    {V : Fin r → Fin h → B} {hV : ∀ i, Ideal.span (Set.range (V i)) = ⊤} {hc'}
    (hf : ∀ i k, f (U i k) = V i k) :
    Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫
        (standardChainSchemeHomOfRows π (a := a) U hU hc).left =
      (standardChainSchemeHomOfRows π V hV hc').left :=
  SpecMap_comp_standardChainSchemeHomOfColumns_left π f fun i k _ ↦ hf i k

/-- In quotient rank one, a family of columns is a family of rows. -/
private theorem exists_standardChainSchemeHomOfRows_eq_ofColumns {U : Fin r → Fin h → Fin 1 → A}
    (hU : ∀ i, Submodule.span A (Set.range (U i)) = ⊤) (hc) :
    ∃ hU' hc', standardChainSchemeHomOfRows π (a := a) (fun i k ↦ U i k 0) hU' hc' =
      standardChainSchemeHomOfColumns π U hU hc := by
  obtain ⟨V, rfl⟩ : ∃ V : Fin r → Fin h → A, (fun i k _ ↦ V i k) = U :=
    ⟨fun i k ↦ U i k 0, funext₂ fun i k ↦ funext fun x ↦ by rw [Subsingleton.elim x 0]⟩
  exact ⟨fun i ↦ Submodule.span_range_eq_top_iff_of_unique.1 (hU i),
    fun i ↦ exists_eq_mulVec_iff.1 (hc i), rfl⟩

/-- Over a local ring, every point of the incidence scheme in quotient rank one is given by
rows. -/
theorem exists_standardChainSchemeHomOfRows_eq [IsLocalRing A]
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap O A))) ⟶ standardChainScheme O π 1 a) :
    ∃ U hU hc, standardChainSchemeHomOfRows π (a := a) U hU hc = g := by
  obtain ⟨U, hU, hc, rfl⟩ := exists_standardChainSchemeHomOfColumns_eq π g
  exact ⟨_, exists_standardChainSchemeHomOfRows_eq_ofColumns π hU hc⟩

/-- The image of a point given by rows `U` lies over the chart of the `i`th Grassmannian at the
basis vector `k` exactly when the entry `U i k` is a unit. -/
theorem range_standardChainSchemeHomOfRows_left_π_subset_iff {U : Fin r → Fin h → A}
    {hU : ∀ i, Ideal.span (Set.range (U i)) = ⊤} {hc} {i : Fin r} {k : Fin h} :
    Set.range ((standardChainSchemeHomOfRows π (a := a) U hU hc).left ≫
        transitionSchemeπ O (Fin h → O) (fun _ ↦ 1) (finRotate r) id
          (standardChainTransition O π a) i) ⊆
        Set.range (chartι O fun _ : Fin 1 ↦ (Pi.single k 1 : Fin h → O)) ↔ IsUnit (U i k) := by
  rw [standardChainSchemeHomOfRows_left_π,
    Module.Grassmannian.range_toSchemeHom_subset_range_chartι_iff,
    Module.Grassmannian.ofColumns_mem_chart_iff, Matrix.isUnit_iff_isUnit_det]
  simp

/-- For a point given by rows `U` over `A`, the image of `p ∈ Spec A` lies over the chart of the
`i`th Grassmannian at the basis vector `k` exactly when the entry `U i k` does not vanish at
`p`. -/
theorem standardChainSchemeHomOfRows_left_π_apply_mem_iff {U : Fin r → Fin h → A}
    {hU : ∀ i, Ideal.span (Set.range (U i)) = ⊤} {hc} {i : Fin r} {k : Fin h}
    (p : Spec (.of A)) :
    transitionSchemeπ O (Fin h → O) (fun _ ↦ 1) (finRotate r) id
        (standardChainTransition O π a) i
          ((standardChainSchemeHomOfRows π (a := a) U hU hc).left p) ∈
        (chartι O fun _ : Fin 1 ↦ (Pi.single k 1 : Fin h → O)).opensRange ↔
      U i k ∉ p.asIdeal := by
  rw [← Scheme.Hom.comp_apply, standardChainSchemeHomOfRows_left_π]
  have : p.asIdeal.IsPrime := p.isPrime
  let f : A →ₐ[O] p.asIdeal.ResidueField := IsScalarTower.toAlgHom O _ _
  obtain ⟨x, hx⟩ : ∃ x, Spec.map (CommRingCat.ofHom (f : A →+* p.asIdeal.ResidueField)) x = p :=
    (PrimeSpectrum.residueField_comap p).ge rfl
  conv_lhs => rw [← hx]
  rw [← Scheme.Hom.comp_apply, ← Module.Grassmannian.toSchemeHom_map,
    Module.Grassmannian.toSchemeHom_apply_mem_opensRange_chartι_iff,
    Module.Grassmannian.map_ofColumns, Module.Grassmannian.ofColumns_mem_chart_iff,
    Matrix.isUnit_iff_isUnit_det]
  simp [f]

/-- A point of the incidence scheme in quotient rank one whose `i`th projection lands in the chart
at the basis vector `κ i`, for every `i`, is given by rows with `κ i`th entries `1`. -/
theorem exists_standardChainSchemeHomOfRows_eq_of_range_subset (κ : Fin r → Fin h)
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap O A))) ⟶ standardChainScheme O π 1 a)
    (hg : ∀ i, Set.range (g.left ≫ transitionSchemeπ O (Fin h → O) (fun _ ↦ 1) (finRotate r) id
        (standardChainTransition O π a) i) ⊆
      Set.range (chartι O fun _ : Fin 1 ↦ (Pi.single (κ i) 1 : Fin h → O))) :
    ∃ U hU hc, standardChainSchemeHomOfRows π (a := a) U hU hc = g ∧ ∀ i, U i (κ i) = 1 := by
  obtain ⟨⟨N, hN⟩, rfl⟩ := transitionSchemeHomEquiv.symm.surjective g
  choose U hU hUN hUκ using fun i ↦ Module.Grassmannian.exists_ofColumns_eq_of_mem_chart <|
    Module.Grassmannian.range_toSchemeHom_subset_range_chartι_iff.1 <|
      transitionSchemeHomEquiv_symm_apply_π ⟨N, hN⟩ i ▸ hg i
  obtain rfl : (fun i ↦ ofColumns O (U i) (hU i)) = N := funext hUN
  obtain ⟨hU', hc', h⟩ := exists_standardChainSchemeHomOfRows_eq_ofColumns π (a := a) hU
    fun i ↦ (map_standardChainTransition_ofColumns_le_iff π i _ _).1 (hN i)
  exact ⟨_, hU', hc', h, fun i ↦ by simpa using congr_fun (hUκ i 0) 0⟩

end Rows

end TauCeti.AlgebraicGeometry
