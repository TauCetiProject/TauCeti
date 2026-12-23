/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.ProjectiveCone
public import TauCeti.RingTheory.Etale.OverPolynomial
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.EtaleChart
public import TauCeti.RingTheory.NoetherNormalization.Cone.Projection
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.Algebra.CharZero.Infinite

/-!
# An étale projection of a generic chart

Let `i : X ⟶ ℙ^N` be injective on points with closed image, and let `c` be an étale chart of `X`
whose point has homogeneous coordinates `w`, embedded by `κ` in a field, with linear forms `Λ`
such that `∑ j, Λ 0 j • w j = 1` and `Λ` is a Noether normalization of `κ ∘ w`
(`exists_generic_chart`).

## Main statements

* `EtaleChart.apply_mem_of_coords_mem`: every value `κ r` lies in each intermediate field that
  contains the `κ (w j)`.
* `EtaleChart.isAlgebraic_of_isNoetherNormalization`: the algebra of `c` is algebraic over the
  polynomial ring in the values of `Λ 1, …, Λ n` (`evalTail`).
* `exists_fiber_mem_of_isOpenSubfunctor`: an open subfunctor through the point with coordinates
  `κ ∘ w` contains every field point on the cone of `κ ∘ w` over some `[1 : q]`.
* `exists_etale_projection`: `n = d`, and an étale chart `U` of `X` with coordinates the values
  `Λ_{l+1}(w')` at coordinates `w'` of its point, `Λ_0(w') = 1`, contains every field point on the
  cone of `κ ∘ w` over some `[1 : q]`.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), file
  `src/Lib/Cohomology/PointClass/LinearIndependence.lean`: declarations
  `New.Variety.EtaleChart.apply_mem_of_coords_mem` and `New.Variety.exists_etale_projection`.
-/

public section

open CategoryTheory Opposite TauCeti.CommAlgCat

universe u

namespace TauCeti.FunctorOfPoints

variable {k : Type u} [Field k] {X : (_root_.CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {N d : ℕ}
  (i : X ⟶ unopUnop _ ⋙ projSpace.{u} k (Fin (N + 1)))

/-- A tuple with a nonzero entry in a field is unimodular. -/
theorem span_range_eq_top_of_ne_zero {K : Type*} [Field K] {v : Fin (N + 1) → K} {j : Fin (N + 1)}
    (hj : v j ≠ 0) : Ideal.span (Set.range v) = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨j, rfl⟩) hj.isUnit

variable {i}

/-- Let `w` be homogeneous coordinates of the point of an étale chart `c`, and `κ` a map from its
algebra to a field `K`. Every value `κ r` lies in each intermediate field `M` of `K` that contains
the values `κ (w j)`: the point of `c` over `K` comes from a point of `c` over `M`. -/
theorem EtaleChart.apply_mem_of_coords_mem (hi : ∀ A, Function.Injective (i.app A))
    (hcl : IsClosedSubfunctor (Subfunctor.range i)) (c : EtaleChart X d) {w : Fin (N + 1) → c.R}
    (hw : Ideal.span (Set.range w) = ⊤) (hpt : i.app _ c.pt = projSpace.mk w hw) {K : Type u}
    [Field K] [Algebra k K] (κ : c.R →ₐ[k] K) (M : IntermediateField k K)
    (hM : ∀ j, κ (w j) ∈ M) (r : c.R) : κ r ∈ M := by
  let κ' : c.R ⟶ _root_.CommAlgCat.of k K := _root_.CommAlgCat.ofHom κ
  have hg : Ideal.span (Set.range (κ'.hom ∘ w)) = ⊤ := by
    rw [Set.range_comp, ← RingHom.coe_coe κ'.hom, ← Ideal.map_span]
    exact (congrArg (Ideal.map (κ'.hom : c.R →+* K)) hw).trans (Ideal.map_top _)
  obtain ⟨j, hj⟩ := exists_isUnit_of_span_eq_top hg
  have hη := app_map_eq_mk i κ' hw hpt hg
  obtain ⟨P, -, -, hPg, hspread⟩ := exists_isHomogeneous_mem_of_isOpenSubfunctor hi hcl
    c.isOpenSubfunctor_locus hg hη (c.mem_locus_obj_iff.2 ⟨κ', rfl⟩)
  -- The coordinates read in `M` lie on the cone and make `P` a unit.
  let v : Fin (N + 1) → _root_.CommAlgCat.of k M := fun j ↦ ⟨κ (w j), hM j⟩
  have hvj : v j ≠ 0 := fun h ↦ hj.ne_zero (congrArg Subtype.val h)
  have hv := span_range_eq_top_of_ne_zero hvj
  have hcone : LiesOnCone k (κ'.hom ∘ w) v :=
    (liesOnCone_refl (k := k) (κ'.hom ∘ w)).of_ker (φ := M.val) (AlgHom.id k M) fun r hr ↦
      Subtype.ext hr
  have hPv : IsUnit (MvPolynomial.aeval v P) := by
    refine Ne.isUnit fun h ↦ hPg ?_
    have := MvPolynomial.comp_aeval_apply (f := v) M.val P
    rw [h, map_zero] at this
    exact this.symm
  obtain ⟨z, hz, hzv⟩ := hspread _ v hv hcone hPv
  obtain ⟨φ, rfl⟩ := c.mem_locus_obj_iff.1 hz
  -- `φ` followed by `M → K` is `κ`, as both carry the point of `c` to the point with coordinates
  -- `κ ∘ w`.
  have hφ : φ ≫ _root_.CommAlgCat.ofHom M.val = κ' := c.map_injective <| hi _ <| by
    beta_reduce
    rw [op_comp, op_comp, Functor.map_comp_apply, hη]
    exact (app_map_eq_mk i (_root_.CommAlgCat.ofHom M.val) hv hzv hg)
  rw [← show (φ ≫ _root_.CommAlgCat.ofHom M.val).hom r = κ r from congrArg (·.hom r) hφ]
  exact (φ.hom r).prop

/-- The map from the polynomial ring in `n` variables sending `X l` to `∑ j, Λ l.succ j • w j`, the
values of the forms `Λ 1, …, Λ n` at `w`. -/
noncomputable abbrev evalTail {A : Type*} [CommRing A] [Algebra k A] {n : ℕ}
    (Λ : Fin (n + 1) → Fin (N + 1) → k) (w : Fin (N + 1) → A) : MvPolynomial (Fin n) k →ₐ[k] A :=
  MvPolynomial.aeval fun l ↦ ∑ j, Λ l.succ j • w j

/-- Let `κ` embed the algebra of an étale chart `c` in a field, let `w` be homogeneous coordinates
of the point of `c`, and let the linear forms `Λ`, with `∑ j, Λ 0 j • w j = 1`, be a Noether
normalization of `κ ∘ w`. Then the algebra of `c` is algebraic over the polynomial ring, mapped by
the values of `Λ 1, …, Λ n` at `w`. -/
theorem EtaleChart.isAlgebraic_of_isNoetherNormalization (hi : ∀ A, Function.Injective (i.app A))
    (hcl : IsClosedSubfunctor (Subfunctor.range i)) (c : EtaleChart X d) {w : Fin (N + 1) → c.R}
    (hw : Ideal.span (Set.range w) = ⊤) (hpt : i.app _ c.pt = projSpace.mk w hw) {K : Type u}
    [Field K] [Algebra k K] {κ : c.R →ₐ[k] K} (hκ : Function.Injective κ) {n : ℕ}
    {Λ : Fin (n + 1) → Fin (N + 1) → k} (hΛ₀ : ∑ j, Λ 0 j • w j = 1)
    (hΛ : IsNoetherNormalization.{u} k Λ (κ ∘ w)) :
    letI := (evalTail Λ w).toRingHom.toAlgebra
    Algebra.IsAlgebraic (MvPolynomial (Fin n) k) c.R := by
  let S := MvPolynomial (Fin n) k
  let y := evalTail Λ w
  let : Algebra S c.R := y.toRingHom.toAlgebra
  let : Algebra c.R K := κ.toRingHom.toAlgebra
  let : Algebra S K := (κ.comp y).toRingHom.toAlgebra
  have : IsScalarTower S c.R K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k S K := IsScalarTower.of_algebraMap_eq fun a ↦ ((κ.comp y).commutes a).symm
  -- `T` is the image of `S` in `K`; the coordinates `κ (w j)` are integral over it.
  let f : Fin n → K := fun l ↦ ∑ j, Λ l.succ j • (κ ∘ w) j
  let T : Subalgebra k K := Algebra.adjoin k (Set.range f)
  have hf : κ.comp y = MvPolynomial.aeval f := by
    rw [MvPolynomial.comp_aeval]
    congr 1
    funext l
    simp only [f, Function.comp_apply, map_sum, map_smul]
  have hT : T = (MvPolynomial.aeval f).range := Algebra.adjoin_range_eq_range_aeval k f
  let φ : S →ₐ[k] T := (MvPolynomial.aeval f).codRestrict T fun s ↦ hT ▸ ⟨s, rfl⟩
  let : Algebra S T := φ.toRingHom.toAlgebra
  have : IsScalarTower S T K := IsScalarTower.of_algebraMap_eq fun s ↦ DFunLike.congr_fun hf s
  have : Algebra.IsIntegral S T := Algebra.isIntegral_of_surjective fun x ↦ by
    obtain ⟨s, hs⟩ : (x : K) ∈ (MvPolynomial.aeval f).range := by
      rw [← hT]
      exact x.prop
    exact ⟨s, Subtype.ext hs⟩
  have hκΛ : ∑ j, Λ 0 j • (κ ∘ w) j = 1 := by
    simp only [Function.comp_apply, ← map_smul, ← map_sum, hΛ₀, map_one]
  -- `M`, the algebraic closure of `S` in `K`, contains the coordinates, hence every `κ r`.
  let M : IntermediateField k K :=
    { (Subalgebra.algebraicClosure S K).restrictScalars k with
      inv_mem' := fun _ hx ↦ IsAlgebraic.inv_iff.2 hx }
  have hM (j : Fin (N + 1)) : κ (w j) ∈ M :=
    (isIntegral_trans (R := S) (A := T) _
      (hΛ.isIntegral_adjoin_succ (liesOnCone_refl _) hκΛ j)).isAlgebraic
  exact ⟨fun r ↦ (isAlgebraic_algebraMap_iff (A := K) hκ).1
    (c.apply_mem_of_coords_mem hi hcl hw hpt κ M hM r)⟩


/-- Along an injective `κ`, a tuple lies on the cone of `w` exactly when it lies on the cone of
`κ ∘ w`. -/
theorem liesOnCone_comp_iff {A L B : Type*} [CommRing A] [Algebra k A] [CommRing L] [Algebra k L]
    [CommRing B] [Algebra k B] {κ : A →ₐ[k] L} (hκ : Function.Injective κ) {w : Fin (N + 1) → A}
    {v : Fin (N + 1) → B} : LiesOnCone k (κ ∘ w) v ↔ LiesOnCone k w v := by
  rw [liesOnCone_iff, liesOnCone_iff]
  refine forall₃_congr fun P n _ ↦ imp_congr_left ?_
  rw [show MvPolynomial.aeval (κ ∘ w) P = κ (MvPolynomial.aeval w P) from
    (MvPolynomial.comp_aeval_apply w κ P).symm, map_eq_zero_iff κ hκ]

/-- Let `κ` embed a domain `A` in a field, `w : Fin (N + 1) → A` with `∑ j, Λ 0 j • w j = 1`, and
let `A` be algebraic over a polynomial ring mapping `X l` to `∑ j, Λ l.succ j • w j`. If an open
subfunctor `V` of `X` contains a point `η` with `i η = [κ ∘ w]`, then for some `q` it contains every
field point `x` with coordinates `v` on the cone of `κ ∘ w`, `Λ 0 (v) = 1` and `Λ l.succ (v) = q l`.
-/
theorem exists_fiber_mem_of_isOpenSubfunctor [Infinite k] (hi : ∀ A, Function.Injective (i.app A))
    (hcl : IsClosedSubfunctor (Subfunctor.range i)) {n : ℕ} {A : Type u} [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra (MvPolynomial (Fin n) k) A] [IsScalarTower k (MvPolynomial (Fin n) k) A]
    {Λ : Fin (n + 1) → Fin (N + 1) → k} {w : Fin (N + 1) → A} (hΛ₀ : ∑ j, Λ 0 j • w j = 1)
    (hmap : ∀ l, algebraMap (MvPolynomial (Fin n) k) A (MvPolynomial.X l) = ∑ j, Λ l.succ j • w j)
    (halg : Algebra.IsAlgebraic (MvPolynomial (Fin n) k) A) {K : Type u} [Field K] [Algebra k K]
    {κ : A →ₐ[k] K} (hκ : Function.Injective κ) (hg : Ideal.span (Set.range (κ ∘ w)) = ⊤)
    {η : X.obj (op (op (_root_.CommAlgCat.of k K)))}
    (hη : i.app _ η = projSpace.mk (A := _root_.CommAlgCat.of k K) _ hg) {V : Subfunctor X}
    (hV : IsOpenSubfunctor V) (hηV : η ∈ V.obj _) :
    ∃ q : Fin n → k, ∀ (K' : _root_.CommAlgCat.{u} k), IsField K' →
      ∀ (x : X.obj (op (op K'))) (v : Fin (N + 1) → K') (hv : Ideal.span (Set.range v) = ⊤),
        LiesOnCone k (κ ∘ w) v → ∑ j, Λ 0 j • v j = 1 →
        (∀ l, ∑ j, Λ l.succ j • v j = algebraMap k K' (q l)) → i.app _ x = projSpace.mk v hv →
        x ∈ V.obj (op (op K')) := by
  obtain ⟨P, -, -, hPg, hspread⟩ :=
    exists_isHomogeneous_mem_of_isOpenSubfunctor hi hcl hV hg hη hηV
  have hPw : MvPolynomial.aeval w P ≠ 0 := fun h ↦
    hPg ((MvPolynomial.comp_aeval_apply w κ P).symm.trans (by rw [h, map_zero]))
  obtain ⟨q, hq⟩ := exists_fiber_aeval_ne_zero_of_isAlgebraic hΛ₀ hmap P hPw
    (halg.isAlgebraic _)
  refine ⟨q, fun K' hK' x v hv hcone hv₀ hvq hxv ↦ ?_⟩
  let := hK'.toField
  have hPv := hq v ((liesOnCone_comp_iff hκ).1 hcone) hv₀ hvq
  obtain ⟨z, hzV, hz⟩ := hspread K' v hv hcone (Ne.isUnit hPv)
  rwa [hi _ (hz.trans hxv.symm)] at hzV

omit i in
/-- The algebra of an étale chart is of finite presentation over `k`. -/
theorem EtaleChart.finitePresentation_R (c : EtaleChart X d) :
    Algebra.FinitePresentation k c.R := by
  let : Algebra (MvPolynomial (Fin d) k) c.R :=
    (MvPolynomial.aeval (R := k) c.coord).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin d) k) c.R := IsScalarTower.of_algHom _
  have : Algebra.Etale (MvPolynomial (Fin d) k) c.R := RingHom.etale_algebraMap.1 c.etale_aeval
  exact Algebra.FinitePresentation.trans k (MvPolynomial (Fin d) k) c.R

/-- **The étale projection of a generic chart.** Let `κ` embed the algebra of an étale chart `c`
of `X` in a field, let `w` be homogeneous coordinates of the point of `c`, and let the linear
forms `Λ` with
`∑ j, Λ 0 j • w j = 1` be a Noether normalization of `κ ∘ w`. Then `n = d`, and there are an étale
chart `U` of dimension `n` whose point has coordinates `w'` on the cone of `κ ∘ w`, with
`Λ 0 (w') = 1` and coordinates `Λ 1 (w'), …, Λ n (w')`, and `q : Fin n → k` such that `U` contains
every field point with coordinates `v` on the cone of `κ ∘ w`, `Λ 0 (v) = 1` and
`Λ l.succ (v) = q l`. -/
theorem exists_etale_projection [CharZero k] (hi : ∀ A, Function.Injective (i.app A))
    (hcl : IsClosedSubfunctor (Subfunctor.range i)) (c : EtaleChart X d) {w : Fin (N + 1) → c.R}
    (hw : Ideal.span (Set.range w) = ⊤) (hpt : i.app _ c.pt = projSpace.mk w hw) {K : Type u}
    [Field K] [Algebra k K] {κ : c.R →ₐ[k] K} (hκ : Function.Injective κ) {n : ℕ}
    {Λ : Fin (n + 1) → Fin (N + 1) → k} (hΛ₀ : ∑ j, Λ 0 j • w j = 1)
    (hΛ : IsNoetherNormalization.{u} k Λ (κ ∘ w)) :
    n = d ∧ ∃ (U : EtaleChart X n) (w' : Fin (N + 1) → U.R) (hw' : Ideal.span (Set.range w') = ⊤)
      (q : Fin n → k), i.app _ U.pt = projSpace.mk w' hw' ∧ LiesOnCone k (κ ∘ w) w' ∧
      ∑ j, Λ 0 j • w' j = 1 ∧ (∀ l, U.coord l = ∑ j, Λ l.succ j • w' j) ∧
      ∀ (K' : _root_.CommAlgCat.{u} k), IsField K' →
        ∀ (x : X.obj (op (op K'))) (v : Fin (N + 1) → K') (hv : Ideal.span (Set.range v) = ⊤),
          LiesOnCone k (κ ∘ w) v → ∑ j, Λ 0 j • v j = 1 →
          (∀ l, ∑ j, Λ l.succ j • v j = algebraMap k K' (q l)) → i.app _ x = projSpace.mk v hv →
          x ∈ U.locus.obj (op (op K')) := by
  have : IsDomain c.R := hκ.isDomain κ.toRingHom
  let S := MvPolynomial (Fin n) k
  let y := evalTail Λ w
  let : Algebra S c.R := y.toRingHom.toAlgebra
  have : IsScalarTower k S c.R := IsScalarTower.of_algHom y
  have halg : Algebra.IsAlgebraic S c.R :=
    c.isAlgebraic_of_isNoetherNormalization hi hcl hw hpt hκ hΛ₀ hΛ
  have : FaithfulSMul S c.R := (faithfulSMul_iff_algebraMap_injective S c.R).2
    (hΛ.algebraicIndependent_succ hΛ₀)
  have := c.finitePresentation_R
  -- Inverting `δ` makes `c` étale over `S`; `U` is `c` on `D(δ)` with the coordinates of `Λ`.
  obtain ⟨δ, hδ, hét⟩ := exists_etale_away_of_isAlgebraic (k := k) (S := S) (A := c.R) halg
  let ι₀ := _root_.CommAlgCat.principalLocalizationMap c.R δ
  let w' : Fin (N + 1) → Localization.Away δ := ι₀.hom ∘ w
  let z : Fin n → Localization.Away δ := fun l ↦ ∑ j, Λ l.succ j • w' j
  have hz : (MvPolynomial.aeval (R := k) z).toRingHom.Etale := by
    have h : (MvPolynomial.aeval (R := k) z).toRingHom = algebraMap S (Localization.Away δ) := by
      refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun l ↦ ?_
      · exact ((MvPolynomial.aeval z).commutes a).trans
          (IsScalarTower.algebraMap_apply k S (Localization.Away δ) a)
      · rw [IsScalarTower.algebraMap_apply S c.R (Localization.Away δ)]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, z, w',
          Function.comp_apply, ← map_smul, ← map_sum]
        exact (_root_.CommAlgCat.principalLocalizationMap_hom_apply _ _ _).trans
          (congrArg _ (MvPolynomial.aeval_X (R := k) (fun l ↦ ∑ j, Λ l.succ j • w j) l).symm)
    rw [h]
    exact RingHom.etale_algebraMap.2 hét
  have : IsDomain (Localization.Away δ) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hδ)
  obtain rfl : n = d := eq_of_etale_aeval hz (c.etale_aeval_away δ)
  let U := c.away δ z hz
  -- The point of `c` over `K` lies in `U`, as `κ δ ≠ 0`.
  let κ' : c.R ⟶ _root_.CommAlgCat.of k K := _root_.CommAlgCat.ofHom κ
  have hg := span_range_comp_eq_top κ' hw
  have hηU : X.map κ'.op.op c.pt ∈ U.locus.obj _ := (c.mem_locus_away_obj_iff δ z hz).2
    ⟨κ', Ne.isUnit fun h ↦ hδ (hκ (h.trans (map_zero κ).symm)), rfl⟩
  obtain ⟨q, hq⟩ := exists_fiber_mem_of_isOpenSubfunctor (A := c.R) hi hcl hΛ₀
    (fun l ↦ MvPolynomial.aeval_X _ l) halg hκ hg (app_map_eq_mk i κ' hw hpt hg)
    U.isOpenSubfunctor_locus hηU
  have hw' : Ideal.span (Set.range w') = ⊤ := span_range_comp_eq_top ι₀ hw
  refine ⟨rfl, U, w', hw', q,
    app_map_eq_mk i ι₀ hw hpt hw', ?_, ?_, fun _ ↦ rfl, hq⟩
  · exact (liesOnCone_refl (k := k) (κ ∘ w)).of_ker (φ := κ) ι₀.hom fun r hr ↦ by
      rw [(map_eq_zero_iff κ hκ).1 hr, map_zero]
  · have h := congrArg ι₀.hom hΛ₀
    rw [map_sum, map_one] at h
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h
    exact (map_smul ι₀.hom _ _).symm

end TauCeti.FunctorOfPoints
