/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Basic
public import TauCeti.KnotTheory.Grid.CyclicInterval.Basic
import TauCeti.AlgebraicGeometry.Morphisms.LocalLift
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.KnotTheory.Grid.CyclicInterval.Rotate
import TauCeti.LinearAlgebra.Unimodular
import TauCeti.RingTheory.Grassmannian.Chart.Locus
import TauCeti.RingTheory.MvPolynomial.Quotient.Polystable

/-!
# Flatness of the standard chain incidence scheme in quotient rank one

Let `O` be a commutative ring, `π ∈ O`, and let `a : Fin r → Fin h` be strictly increasing. The
incidence scheme `TauCeti.AlgebraicGeometry.standardChainScheme O π 1 a` classifies the families
`F_i ⊆ A^h`, `i ∈ ℤ/r`, of kernels of quotients of rank one that are compatible with the
transitions of the standard periodic lattice chain `a`. For the full chain in `O^h` over a
discrete valuation ring this is the Drinfeld case, the Iwahori local model of `GL_h` with
one-dimensional quotients. This file proves that the scheme is flat over `O`, that its base change
to every reduced `O`-algebra is reduced, and that it is the schematic closure of its generic
fibre. There is no hypothesis on `O` or `π`: the ring need not be a discrete valuation ring, and
`π` may be zero, a zero divisor or a unit.

## The proof

Over a local `O`-algebra `A`, every `F_i` is the kernel of a linear form, given by a row
`U_i : Fin h → A` with an invertible entry, and compatibility with the `i`th transition says that
`D_i(k) U_i(k) = c_i U_{i+1}(k)` for all `k` and some `c_i ∈ A`, where `D_i(k)` is `π` if `i` is
the unique step `s(k)` that rescales the basis vector `e_k`, and `1` otherwise. Following the
equations around the period from `s(k)` gives

`U_i(k) = (∏ c_t) y_k`, `y_k = U_{s(k)}(k)`,

where `t` runs over the half-open cyclic interval from `i` to `s(k)`, and going once around the
period gives `∏ c_i = π`. Conversely, any `c` with `∏ c_i = π` and any `y` give rows satisfying
the equations. So every point over `A` comes from one of the open subschemes of

`Spec O[c_0, …, c_{r-1}]/(∏ c_i - π) [y_0, …, y_{h-1}]`,

indexed by `κ : Fin r → Fin h`, on which the entries `U_i(κ i)` are invertible. These charts are
flat over `O`, and reduced when `O` is, because `O[c]/(∏ c_i - π)` is free, and reduced when `O`
is. They are not open subschemes of the incidence scheme, since rescaling the rows changes `c` and
`y` but not the point. But every morphism from the spectrum of a local ring to the incidence
scheme lifts to one of them, and that is enough to descend flatness and reducedness.

## Main definitions

* `TauCeti.AlgebraicGeometry.standardChainRow s c y`: the rows with coordinates `c` and `y`.

## Main results

* `TauCeti.AlgebraicGeometry.algebraMap_standardChainDiag_mul_standardChainRow`,
  `TauCeti.AlgebraicGeometry.prod_eq_and_eq_standardChainRow`: rows with such coordinates and
  `∏ c_i = π` satisfy the equations of the chain; conversely, rows satisfying these equations have
  such coordinates if the entries of one of the rows generate the unit ideal.
* `TauCeti.AlgebraicGeometry.flat_standardChainScheme_one_hom`: the incidence scheme in quotient
  rank one is flat over `O`.
* `TauCeti.AlgebraicGeometry.isReduced_pullback_standardChainScheme_one_hom`,
  `TauCeti.AlgebraicGeometry.geometricallyReduced_standardChainScheme_one_hom`,
  `TauCeti.AlgebraicGeometry.isReduced_standardChainScheme_one_left`: its base change to a reduced
  algebra is reduced; in particular its geometric fibres are reduced, and it is reduced when `O`
  is.
* `TauCeti.AlgebraicGeometry.isSchemeTheoreticallyDominant_pullback_fst_standardChainScheme_one`,
  `TauCeti.AlgebraicGeometry.ker_pullback_fst_comp_transitionSchemeι_one`: its generic fibre is
  schematically dense, so the incidence scheme is the schematic closure of its generic fibre in
  the product of the Grassmannians.

## References

* U. Görtz, *On the flatness of models of certain Shimura varieties of PEL-type*, Math. Ann. 321
  (2001), §4, for the coordinate description of the chain and the flatness theorem in every rank.
* M. Rapoport, Th. Zink, *On the Drinfeld moduli problem of p-divisible groups*, Camb. J. Math. 5
  (2017), for the role of the rank-one case in the Drinfeld moduli problem.
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry TensorProduct
open Module.Grassmannian (ofRow rowForm)

namespace TauCeti.AlgebraicGeometry

variable {h r : ℕ}

/-! ### Rows satisfying the equations of the chain -/

section Row

/-- The rows with coordinates `c` and `y`: if the basis vector `k` is rescaled at the step `s k`,
the `k`th entry of the `i`th row is `y k` times the product of the `c t` over the half-open cyclic
interval from `i` to `s k`. -/
noncomputable def standardChainRow {A : Type*} [CommMonoid A] (s : Fin h → Fin r) (c : Fin r → A)
    (y : Fin h → A) (i : Fin r) (k : Fin h) : A :=
  (∏ t ∈ Grid.cIco i (s k), c t) * y k

/-- The entries of the rows with given coordinates. -/
theorem standardChainRow_apply {A : Type*} [CommMonoid A] (s : Fin h → Fin r) (c : Fin r → A)
    (y : Fin h → A) (i : Fin r) (k : Fin h) :
    standardChainRow s c y i k = (∏ t ∈ Grid.cIco i (s k), c t) * y k :=
  (rfl)

/-- The entry of the row at the step rescaling the basis vector `k` is the coordinate `y k`. -/
@[simp]
theorem standardChainRow_apply_self {A : Type*} [CommMonoid A] (s : Fin h → Fin r) (c : Fin r → A)
    (y : Fin h → A) (k : Fin h) : standardChainRow s c y (s k) k = y k := by
  simp [standardChainRow_apply]

variable {O A : Type*} [CommRing O] [CommRing A] [Algebra O A] (π : O) {a : Fin r → Fin h}
  {s : Fin h → Fin r}

/-- If the coordinates `c` multiply to `π`, then the rows with coordinates `c` and `y` satisfy the
equations of the chain: the `i`th transition pulls the `i`th row back to `c i` times the next
row. -/
theorem algebraMap_standardChainDiag_mul_standardChainRow
    (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k) {c : Fin r → A}
    (hc : ∏ i, c i = algebraMap O A π) (y : Fin h → A) (i : Fin r) (k : Fin h) :
    algebraMap O A (standardChainDiag π a i k) * standardChainRow s c y i k =
      c i * standardChainRow s c y (finRotate r i) k := by
  simp only [standardChainRow_apply, ← mul_assoc]
  congr 1
  by_cases hik : i = s k
  · rw [standardChainDiag_of_mem π ((hs i k).2 hik), ← hik, Grid.cIco_self, Finset.prod_empty,
      mul_one, Grid.cIco_finRotate_self, Finset.mul_prod_erase _ _ (Finset.mem_univ i), hc]
  · rw [standardChainDiag_of_notMem π (mt (hs i k).1 hik), map_one, one_mul,
      Grid.cIco_eq_insert_cIco_finRotate hik, Finset.prod_insert (by simp)]

/-- **Coordinates of a chain of rows.** If the rows `U` satisfy the equations of the chain with
coefficients `c`, and the entries of one of them generate the unit ideal, then `c` multiplies to
`π` and `U` is the family of rows with coordinates `c` and `k ↦ U (s k) k`. -/
theorem prod_eq_and_eq_standardChainRow (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k)
    {U : Fin r → Fin h → A} {c : Fin r → A}
    (hU : ∀ i k, algebraMap O A (standardChainDiag π a i k) * U i k = c i * U (finRotate r i) k)
    {i₀ : Fin r} (hu : Ideal.span (Set.range (U i₀)) = ⊤) :
    ∏ i, c i = algebraMap O A π ∧ U = standardChainRow s c fun k ↦ U (s k) k := by
  -- away from the step `s k` the transitions do not rescale `e_k`, so each equation moves the
  -- entry one place along the cycle
  have key (i : Fin r) (k : Fin h) : U i k = (∏ t ∈ Grid.cIco i (s k), c t) * U (s k) k := by
    induction hn : (Grid.cIco i (s k)).card generalizing i with
    | zero =>
      by_cases hik : i = s k
      · simp [← hik]
      · exact absurd (Finset.card_eq_zero.1 hn) (Finset.ne_empty_of_mem (Grid.left_mem_cIco hik))
    | succ n ih =>
      have hik : i ≠ s k := by rintro rfl; simp at hn
      have hi : i ∉ Grid.cIco (finRotate r i) (s k) := by simp
      rw [Grid.cIco_eq_insert_cIco_finRotate hik, Finset.card_insert_of_notMem hi] at hn
      have := hU i k
      rw [standardChainDiag_of_notMem π (mt (hs i k).1 hik), map_one, one_mul] at this
      rw [this, ih _ (Nat.succ_injective hn), Grid.cIco_eq_insert_cIco_finRotate hik,
        Finset.prod_insert hi, mul_assoc]
  refine ⟨?_, funext₂ key⟩
  -- once around the cycle from `s k` compares `π` and `∏ c` on the entry at `s k`
  have hy (k : Fin h) : (∏ i, c i) * U (s k) k = algebraMap O A π * U (s k) k := by
    have := hU (s k) k
    rw [standardChainDiag_of_mem π ((hs _ _).2 rfl), key (finRotate r _), ← mul_assoc,
      Grid.cIco_finRotate_self, Finset.mul_prod_erase _ _ (Finset.mem_univ _)] at this
    exact this.symm
  have hle : Ideal.span (Set.range (U i₀)) ≤
      LinearMap.ker (LinearMap.mulLeft A (∏ i, c i - algebraMap O A π)) := by
    rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.mulLeft_apply, key, mul_left_comm, sub_mul,
      hy, sub_self, mul_zero]
  simpa [sub_eq_zero] using (hu.ge.trans hle) (Submodule.mem_top (x := (1 : A)))

end Row

/-! ### Families of points given by rows -/

section RowFamily

variable {O A : Type u} [CommRing O] [CommRing A] [Algebra O A] (π : O) {a : Fin r → Fin h}

/-- The `i`th transition carries the point with homogeneous coordinates `V` into the point with
homogeneous coordinates `U` exactly when it pulls `U` back to a multiple of `V`. -/
private theorem map_transition_ofRow_le_iff (i : Fin r) {U V : Fin h → A}
    (hU : Ideal.span (Set.range U) = ⊤) (hV : Ideal.span (Set.range V) = ⊤) :
    (ofRow O V hV).toSubmodule.map ((standardChainTransition O π a i).baseChange A) ≤
        (ofRow O U hU).toSubmodule ↔
      ∃ c : A, ∀ k, algebraMap O A (standardChainDiag π a i k) * U k = c * V k := by
  have (k : Fin h) : standardChainTransition O π a i (Pi.single k 1) =
      standardChainDiag π a i k • Pi.single k 1 := by
    ext l
    rcases eq_or_ne l k with rfl | hl <;> simp [*]
  simp_rw [Module.Grassmannian.map_toSubmodule_ofRow_le_iff, LinearMap.baseChange_tmul, this,
    TensorProduct.tmul_smul, ← algebraMap_smul A (standardChainDiag π a i _), map_smul,
    Module.Grassmannian.rowForm_tmul_single, one_mul, smul_eq_mul]

/-- The point of the incidence scheme given by rows satisfying the equations of the chain. -/
private noncomputable def rowFamily (U : Fin r → Fin h → A)
    (hU : ∀ i, Ideal.span (Set.range (U i)) = ⊤)
    (hc : ∀ i, ∃ c : A, ∀ k, algebraMap O A (standardChainDiag π a i k) * U i k =
      c * U (finRotate r i) k) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap O A))) ⟶ standardChainScheme O π 1 a :=
  transitionSchemeHomEquiv.symm ⟨fun i ↦ ofRow O (U i) (hU i), fun i ↦
    (map_transition_ofRow_le_iff π i _ _).2 (hc i)⟩

/-- Over a local ring, every point of the incidence scheme is given by rows. -/
private theorem exists_rowFamily_eq [IsLocalRing A]
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap O A))) ⟶
      standardChainScheme O π 1 a) : ∃ U hU hc, rowFamily π (a := a) U hU hc = g := by
  obtain ⟨⟨N, hN⟩, rfl⟩ := transitionSchemeHomEquiv.symm.surjective g
  choose U hU hUN using fun i ↦ Module.Grassmannian.exists_ofRow_eq (N i)
  obtain rfl : (fun i ↦ ofRow O (U i) (hU i)) = N := funext hUN
  exact ⟨U, hU, fun i ↦ (map_transition_ofRow_le_iff π i _ _).1 (hN i), rfl⟩

/-- Base change of a point given by rows applies the ring map to the entries. -/
private theorem specMap_comp_rowFamily {B : Type u} [CommRing B] [Algebra O B] (f : A →+* B)
    (hfO : f.comp (algebraMap O A) = algebraMap O B)
    {U : Fin r → Fin h → A} {hU : ∀ i, Ideal.span (Set.range (U i)) = ⊤} {hc}
    {V : Fin r → Fin h → B} {hV : ∀ i, Ideal.span (Set.range (V i)) = ⊤} {hc'}
    (hf : ∀ i k, f (U i k) = V i k) :
    Spec.map (CommRingCat.ofHom f) ≫ (rowFamily π (a := a) U hU hc).left =
      (rowFamily π V hV hc').left := by
  obtain rfl : (fun i ↦ f ∘ U i) = V := funext₂ hf
  let f' : A →ₐ[O] B := { f with commutes' x := congr($hfO x) }
  refine transitionScheme_hom_ext ?_ fun i ↦ ?_
  · rw [Category.assoc, Over.w, Over.w]
    simp only [Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hfO]
  · rw [Category.assoc, rowFamily, rowFamily, transitionSchemeHomEquiv_symm_apply_π,
      transitionSchemeHomEquiv_symm_apply_π]
    exact (Module.Grassmannian.toSchemeHom_map f' _).symm.trans
      congr(Module.Grassmannian.toSchemeHom $(Module.Grassmannian.map_ofRow f' _ (hU i)))

end RowFamily

/-! ### The charts -/

section ChartRing

open _root_.MvPolynomial

variable {O : Type u} [CommRing O] (K : Type u) [CommRing K] [Algebra O K] (π : O)
  (s : Fin h → Fin r)

/-- The ring `K[c]/(∏ c_i - π)[y]` of all coordinates. -/
private abbrev CoordinateRing (h r : ℕ) : Type u :=
  MvPolynomial (Fin h) (PolystableBlock K (Fin r) (algebraMap O K π))

/-- The coordinate `c_i`. -/
private noncomputable def coordinate (i : Fin r) : CoordinateRing K π h r :=
  C (Ideal.Quotient.mk _ (X i))

private theorem prod_coordinate :
    ∏ i, coordinate K π (h := h) i = algebraMap O (CoordinateRing K π h r) π := by
  simp_rw [coordinate, ← map_prod, PolystableBlock.mk_prod_X]
  rw [_root_.MvPolynomial.algebraMap_apply, ← Ideal.Quotient.mk_algebraMap,
    _root_.MvPolynomial.algebraMap_apply]

/-- The universal rows. -/
private noncomputable def universalRow : Fin r → Fin h → CoordinateRing K π h r :=
  standardChainRow s (coordinate K π) X

/-- The coordinate ring of the chart on which the entry `κ i` of the `i`th row is invertible, for
every `i`. -/
private abbrev ChartRing (κ : Fin r → Fin h) : Type u :=
  Localization.Away (∏ i, universalRow K π s i (κ i))

private theorem flat_chartRing [NeZero r] (κ : Fin r → Fin h) :
    Module.Flat K (ChartRing K π s κ) :=
  .trans K (CoordinateRing K π h r) _

private theorem isUnit_algebraMap_universalRow (κ : Fin r → Fin h) (i : Fin r) :
    IsUnit (algebraMap _ (ChartRing K π s κ) (universalRow K π s i (κ i))) := by
  have := IsLocalization.Away.algebraMap_isUnit (S := ChartRing K π s κ)
    (∏ i, universalRow K π s i (κ i))
  rw [map_prod, IsUnit.prod_univ_iff] at this
  exact this i

/-- The universal property of the chart: coordinates over `A` for which the entries `κ i` of the
rows are invertible come from a homomorphism of `K`-algebras. -/
private theorem exists_chartRing_algHom {A : Type u} [CommRing A] [Algebra K A]
    {κ : Fin r → Fin h} {c : Fin r → A} {y : Fin h → A}
    (hc : ∏ i, c i = algebraMap K A (algebraMap O K π))
    (hu : ∀ i, IsUnit (standardChainRow s c y i (κ i))) :
    ∃ f : ChartRing K π s κ →ₐ[K] A, ∀ i k,
      f (algebraMap _ _ (universalRow K π s i k)) = standardChainRow s c y i k := by
  let b : PolystableBlock K (Fin r) (algebraMap O K π) →ₐ[K] A :=
    Ideal.Quotient.liftₐ _ (aeval c) fun p hp ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
      simp [hc]
  let g : CoordinateRing K π h r →ₐ[K] A := aevalTower b y
  have hg (i k) : g (universalRow K π s i k) = standardChainRow s c y i k := by
    have hb (t) : b (Ideal.Quotient.mk _ (X t)) = c t := by
      rw [← Ideal.Quotient.mkₐ_eq_mk K, ← AlgHom.comp_apply, Ideal.Quotient.liftₐ_comp, aeval_X]
    simp [g, universalRow, coordinate, standardChainRow_apply, hb]
  refine ⟨IsLocalization.liftAlgHom (M := .powers (∏ i, universalRow K π s i (κ i))) (f := g) ?_,
    fun i k ↦ by
      rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, hg]⟩
  rintro ⟨_, n, rfl⟩
  simpa [hg] using (IsUnit.prod_univ_iff.2 hu).pow n

end ChartRing

/-! ### Flatness and reducedness -/

section Main

variable {O : Type u} [CommRing O] (K : Type u) [CommRing K] [Algebra O K] (π : O)
  {a : Fin r → Fin h}

/-- Every point of the incidence scheme over a local `K`-algebra factors through a chart that is
flat over `K`, and reduced when `K` is. -/
private theorem exists_chart (ha : StrictMono a) {A : Type u} [CommRing A] [IsLocalRing A]
    [Algebra O A] [Algebra K A] [IsScalarTower O K A]
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap O A))) ⟶
      standardChainScheme O π 1 a) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra O B) (_ : Algebra K B)
      (_ : IsScalarTower O K B)
      (p : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap O B))) ⟶ standardChainScheme O π 1 a)
      (f : B →ₐ[K] A), Module.Flat K B ∧ (_root_.IsReduced K → _root_.IsReduced B) ∧
        Spec.map (CommRingCat.ofHom (f : B →+* A)) ≫ p.left = g.left := by
  obtain ⟨U, hU, hUc, rfl⟩ := exists_rowFamily_eq π g
  have hO {B : Type u} [CommRing B] [Algebra O B] [Algebra K B] [IsScalarTower O K B]
      (f : B →ₐ[K] A) : (f : B →+* A).comp (algebraMap O B) = algebraMap O A := by
    rw [IsScalarTower.algebraMap_eq O K B, ← RingHom.comp_assoc, f.comp_algebraMap,
      ← IsScalarTower.algebraMap_eq]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · -- for the empty chain there is no condition, and `K` itself is a chart
    exact ⟨K, _, _, _, inferInstance, rowFamily π nofun nofun nofun, Algebra.ofId K A,
      inferInstance, id, specMap_comp_rowFamily π _ (hO _) nofun⟩
  have : NeZero r := ⟨hr.ne'⟩
  choose s hs using existsUnique_mem_standardChainStep ha
  have hs' (i k) : k ∈ standardChainStep a i ↔ i = s k :=
    ⟨(hs k).2 i, fun h ↦ h ▸ (hs k).1⟩
  -- the coordinates of the given point, and an invertible entry in each of its rows
  have ⟨c, hc⟩ := Classical.skolem.1 hUc
  obtain ⟨hprod, hrow⟩ := prod_eq_and_eq_standardChainRow π hs' hc (hU 0)
  choose κ hκ using fun i ↦ Module.isUnimodular_iff_exists_isUnit.1
    (Module.isUnimodular_pi_iff_span_range_eq_top.2 (hU i))
  rw [IsScalarTower.algebraMap_apply O K A] at hprod
  rw [hrow] at hκ
  obtain ⟨f, hf⟩ := exists_chartRing_algHom K π s hprod hκ
  let e : CoordinateRing K π h r →ₐ[O] ChartRing K π s κ := IsScalarTower.toAlgHom O _ _
  refine ⟨ChartRing K π s κ, _, _, _, inferInstance,
    rowFamily π (fun i k ↦ e (universalRow K π s i k))
      (fun i ↦ Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨κ i, rfl⟩)
        (isUnit_algebraMap_universalRow K π s κ i))
      (fun i ↦ ⟨e (coordinate K π i), fun k ↦ ?_⟩), f,
    flat_chartRing K π s κ, fun _ ↦ inferInstance,
    specMap_comp_rowFamily π _ (hO f) fun i k ↦ (hf i k).trans congr($hrow i k).symm⟩
  rw [← e.commutes, ← map_mul, ← map_mul]
  exact congrArg e
    (algebraMap_standardChainDiag_mul_standardChainRow π hs' (prod_coordinate K π) _ i k)

/-- The same factorization in terms of morphisms of schemes over `Spec K`. -/
private theorem exists_factorization (ha : StrictMono a) {A : CommRingCat.{u}} [IsLocalRing A]
    (φ : .of K ⟶ A) (g : Spec A ⟶ (standardChainScheme O π 1 a).left)
    (hg : g ≫ (standardChainScheme O π 1 a).hom =
      Spec.map φ ≫ Spec.map (CommRingCat.ofHom (algebraMap O K))) :
    ∃ (B : CommRingCat.{u}) (ψ : .of K ⟶ B) (p : Spec B ⟶ (standardChainScheme O π 1 a).left)
      (f : B ⟶ A), ψ.hom.Flat ∧ (_root_.IsReduced K → _root_.IsReduced B) ∧
        p ≫ (standardChainScheme O π 1 a).hom =
          Spec.map ψ ≫ Spec.map (CommRingCat.ofHom (algebraMap O K)) ∧
        ψ ≫ f = φ ∧ Spec.map f ≫ p = g := by
  let : Algebra K A := φ.hom.toAlgebra
  let : Algebra O A := (φ.hom.comp (algebraMap O K)).toAlgebra
  have : IsScalarTower O K A := .of_algebraMap_eq' rfl
  obtain ⟨B, _, _, _, _, p, f, hflat, hred, hpf⟩ := exists_chart K π ha (A := A)
    (Over.homMk (V := standardChainScheme O π 1 a) g (by
      simp only [hg, Over.mk_hom, CommRingCat.ofHom_comp, Spec.map_comp,
        RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]))
  refine ⟨.of B, CommRingCat.ofHom (algebraMap K B), p.left, CommRingCat.ofHom f,
    RingHom.flat_algebraMap_iff.2 hflat, hred, ?_, CommRingCat.hom_ext f.comp_algebraMap, hpf⟩
  simp only [Over.w, Over.mk_hom, IsScalarTower.algebraMap_eq O K B, CommRingCat.ofHom_comp,
    Spec.map_comp]

private theorem specMap_algebraMap_self :
    Spec.map (CommRingCat.ofHom (algebraMap O O)) = 𝟙 _ := by
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

/-- **Flatness in quotient rank one.** The incidence scheme of a standard periodic lattice chain
in quotient rank one is flat over the base, for every commutative ring `O` and every `π`.

The chain has to be strictly increasing. For `h = 2` and the constant family `a` on two indices,
both transitions are multiplication by `π`; over a discrete valuation ring with uniformizer `π`
the generic fibre is then the diagonal `ℙ¹` and the special fibre is `ℙ¹ × ℙ¹`. -/
theorem flat_standardChainScheme_one_hom (ha : StrictMono a) :
    Flat (standardChainScheme O π 1 a).hom := by
  refine .of_forall_exists_fromSpecStalk_lift _ fun x ↦ ?_
  obtain ⟨φ, hφ⟩ := Spec.map_surjective
    ((standardChainScheme O π 1 a).left.fromSpecStalk x ≫ (standardChainScheme O π 1 a).hom)
  obtain ⟨B, ψ, p, f, hψ, -, hp, -, hf⟩ := exists_factorization O π ha φ _
    (hφ.symm.trans (by rw [specMap_algebraMap_self, Category.comp_id]))
  refine ⟨_, p, _, hf, ?_⟩
  rw [hp, specMap_algebraMap_self, Category.comp_id]
  exact Flat.SpecMap_iff.2 hψ

/-- The base change of the incidence scheme in quotient rank one to a reduced algebra over the
base is reduced. -/
theorem isReduced_pullback_standardChainScheme_one_hom [_root_.IsReduced K] (ha : StrictMono a) :
    IsReduced (pullback (standardChainScheme O π 1 a).hom
      (Spec.map (CommRingCat.ofHom (algebraMap O K)))) := by
  refine isReduced_of_forall_exists_fromSpecStalk_lift fun x ↦ ?_
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (Scheme.fromSpecStalk _ x ≫ pullback.snd _ _)
  obtain ⟨B, ψ, p, f, -, hB, hp, hψ, hf⟩ := exists_factorization K π ha φ
    (Scheme.fromSpecStalk _ x ≫ pullback.fst _ _)
    (by rw [hφ, Category.assoc, Category.assoc, pullback.condition])
  have := hB ‹_›
  refine ⟨_, pullback.lift p (Spec.map ψ) hp, Spec.map f, pullback.hom_ext ?_ ?_, inferInstance⟩
  · rw [Category.assoc, pullback.lift_fst, hf]
  · rw [Category.assoc, pullback.lift_snd, ← hφ, ← Spec.map_comp, hψ]

/-- The geometric fibres of the incidence scheme in quotient rank one are reduced. In particular,
over a discrete valuation ring its geometric special fibre is reduced. -/
theorem geometricallyReduced_standardChainScheme_one_hom (ha : StrictMono a) :
    GeometricallyReduced (standardChainScheme O π 1 a).hom :=
  (geometricallyReduced_iff _).2 <|
    geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.2 fun K _ _ ↦
      isReduced_pullback_standardChainScheme_one_hom K π ha

/-- The incidence scheme in quotient rank one over a reduced ring is reduced. -/
theorem isReduced_standardChainScheme_one_left [_root_.IsReduced O] (ha : StrictMono a) :
    IsReduced (standardChainScheme O π 1 a).left := by
  have := isReduced_pullback_standardChainScheme_one_hom O π ha
  have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap O O))) := by
    rw [specMap_algebraMap_self]
    infer_instance
  exact isReduced_of_isOpenImmersion (inv (pullback.fst (standardChainScheme O π 1 a).hom
    (Spec.map (CommRingCat.ofHom (algebraMap O O)))))

/-! ### The schematic closure of the generic fibre -/

/-- The base change of the incidence scheme in quotient rank one to an algebra `K` containing `O`
is schematically dense in it. For a domain `O` with fraction field `K`, this is the generic
fibre. -/
theorem isSchemeTheoreticallyDominant_pullback_fst_standardChainScheme_one (ha : StrictMono a)
    (hK : Function.Injective (algebraMap O K)) :
    IsSchemeTheoreticallyDominant (pullback.fst (standardChainScheme O π 1 a).hom
      (Spec.map (CommRingCat.ofHom (algebraMap O K)))) := by
  have := flat_standardChainScheme_one_hom π ha
  have := (isSchemeTheoreticallyDominant_SpecMap_iff (CommRingCat.ofHom (algebraMap O K))).2 hK
  infer_instance

/-- **The incidence scheme is the schematic closure of its generic fibre.** In quotient rank one,
the ideal sheaf of the schematic image of the generic fibre in the product of the Grassmannians is
the ideal sheaf `TauCeti.AlgebraicGeometry.transitionIncidence` of the incidence scheme. -/
theorem ker_pullback_fst_comp_transitionSchemeι_one (ha : StrictMono a)
    (hK : Function.Injective (algebraMap O K)) :
    (pullback.fst (standardChainScheme O π 1 a).hom
        (Spec.map (CommRingCat.ofHom (algebraMap O K))) ≫
      (transitionSchemeι O (Fin h → O) (fun _ ↦ 1) (finRotate r) id
        (standardChainTransition O π a)).left).ker =
      transitionIncidence O (Fin h → O) (fun _ ↦ 1) (finRotate r) id
        (standardChainTransition O π a) := by
  have := isSchemeTheoreticallyDominant_pullback_fst_standardChainScheme_one K π ha hK
  rw [Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant, ker_transitionSchemeι]

end Main

end TauCeti.AlgebraicGeometry
