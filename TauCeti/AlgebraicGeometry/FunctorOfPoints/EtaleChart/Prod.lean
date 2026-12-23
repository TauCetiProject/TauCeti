/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.EtaleChart
public import TauCeti.Algebra.Category.CommAlgCat.CutsOutLocus
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Unramified.Finite
import TauCeti.RingTheory.Etale.Coordinates

/-!
# Products of étale charts and charts near the diagonal

For étale charts `a` of `F` (on `R_a`, with coordinates `x`) and `b` of `G` (on `R_b`, with
coordinates `y`), both presheaves on the affine site of a commutative ring `k`, the product chart
`TauCeti.FunctorOfPoints.EtaleChart.prod a b` of `F ⊗ G` lives on `R_a ⊗[k] R_b`, with
coordinates `xᵢ ⊗ 1` followed by `1 ⊗ yⱼ`. Its locus is the set of pairs whose components lie in
the loci of `a` and `b`.

For a chart `c` of `F`, the two points of `F` with values in `R ⊗[k] R` given by the two
inclusions agree exactly where a fixed element `e` is a unit and the coordinates `xᵢ ⊗ 1` and
`1 ⊗ xᵢ` agree, as `R` is unramified over the polynomial ring of its coordinates. Restricting
`c.prod c` to the locus where `e` is a unit gives a chart of `F ⊗ F` near the diagonal whose
coordinate differences cut out the diagonal.

## Main definitions

* `TauCeti.FunctorOfPoints.EtaleChart.prod`: the product of two étale charts.

## Main results

* `TauCeti.FunctorOfPoints.EtaleChart.mem_locus_prod_obj_iff`: the locus of the product chart.
* `TauCeti.FunctorOfPoints.EtaleChart.exists_map_tensorInl_pt_eq_iff`: where the two points of a
  chart with values in `R ⊗[k] R` agree.
* `TauCeti.FunctorOfPoints.EtaleChart.exists_chart_near_diagonal`: a chart of `F ⊗ F` near the
  diagonal whose coordinate differences cut out the diagonal.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6`, file
  `src/Lib/General/Geometry/EtaleCharts.lean` (declarations `New.Variety.EtaleChart.prod`,
  `New.Variety.EtaleChart.mem_locus_prod_iff`, `New.Variety.EtaleChart.exists_eq_iff_coordinate_eq`)
  and file `src/Lib/Cohomology/Hodge/DiagonalClass.lean` (declarations
  `New.Variety.EtaleChart.exists_chart_near_diagonal`,
  `New.Variety.EtaleChart.cutsOutLocus_diagonal_away`,
  `New.Variety.EtaleChart.diag_mem_locus_away`); Apache 2.0, Copyright 2026 Anthropic, PBC. The
  statements and proofs are adapted from these declarations.
-/

public section

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct

universe u

namespace TauCeti.FunctorOfPoints

open _root_.CommAlgCat

variable {k : Type u} [CommRing k]

namespace EtaleChart

variable {F G : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d n : ℕ}

/-- The algebra of an étale chart is finitely presented over `k`. -/
lemma finitePresentation_R (c : EtaleChart F d) : Algebra.FinitePresentation k c.R := by
  algebraize [(MvPolynomial.aeval (R := k) c.coord).toRingHom]
  have : Algebra.FinitePresentation (MvPolynomial (Fin d) k) c.R :=
    (RingHom.etale_algebraMap.1 c.etale_aeval).finitePresentation
  exact Algebra.FinitePresentation.trans k (MvPolynomial (Fin d) k) c.R

variable (a : EtaleChart F d) (b : EtaleChart G n)

/-- The first inclusion `R_a ⟶ R_a ⊗[k] R_b`. -/
abbrev tensorInl : a.R ⟶ CommAlgCat.of k (a.R ⊗[k] b.R) :=
  (CommAlgCat.binaryCofan a.R b.R).inl

/-- The second inclusion `R_b ⟶ R_a ⊗[k] R_b`. -/
abbrev tensorInr : b.R ⟶ CommAlgCat.of k (a.R ⊗[k] b.R) :=
  (CommAlgCat.binaryCofan a.R b.R).inr

/-- The point of `F ⊗ G` with values in `R_a ⊗[k] R_b` given by the points of `a` and `b`. -/
def prodPt : (F ⊗ G).obj (op (op (CommAlgCat.of k (a.R ⊗[k] b.R)))) :=
  (F.map (tensorInl a b).op.op a.pt, G.map (tensorInr a b).op.op b.pt)

/-- The image of the point of the product chart along `χ` has the images along the restrictions of
`χ` as components. -/
lemma map_prodPt {A : CommAlgCat.{u} k} (χ : CommAlgCat.of k (a.R ⊗[k] b.R) ⟶ A) :
    (F ⊗ G).map χ.op.op (prodPt a b) =
      (F.map (tensorInl a b ≫ χ).op.op a.pt, G.map (tensorInr a b ≫ χ).op.op b.pt) := by
  simp only [op_comp, Functor.map_comp_apply]
  rfl

/-- The coordinates of the product chart: those of `a` followed by those of `b`. -/
noncomputable def prodCoord : Fin (d + n) → a.R ⊗[k] b.R :=
  Fin.append (fun i ↦ a.coord i ⊗ₜ 1) fun j ↦ 1 ⊗ₜ b.coord j

/-- The first `d` coordinates of the product chart are those of `a`. -/
@[simp]
lemma prodCoord_castAdd (i : Fin d) : prodCoord a b (Fin.castAdd n i) = a.coord i ⊗ₜ 1 :=
  Fin.append_left _ _ i

/-- The last `n` coordinates of the product chart are those of `b`. -/
@[simp]
lemma prodCoord_natAdd (j : Fin n) : prodCoord a b (Fin.natAdd d j) = 1 ⊗ₜ b.coord j :=
  Fin.append_right _ _ j

/-- The coordinates of the product chart are étale. -/
lemma etale_aeval_prodCoord :
    (MvPolynomial.aeval (R := k) (prodCoord a b)).toRingHom.Etale := by
  have := a.finitePresentation_R
  have := b.finitePresentation_R
  have : Algebra.FinitePresentation a.R (a.R ⊗[k] b.R) := inferInstance
  have : Algebra.FinitePresentation k (a.R ⊗[k] b.R) :=
    Algebra.FinitePresentation.trans k a.R (a.R ⊗[k] b.R)
  refine (TauCeti.etale_aeval_iff (x := prodCoord a b)).2 ?_
  intro A B _ _ _ _ π hπ hsq ζ v hv
  have hfa : (MvPolynomial.aeval (R := k) a.coord).toRingHom.FormallyEtale :=
    a.etale_aeval.formallyEtale
  have hfb : (MvPolynomial.aeval (R := k) b.coord).toRingHom.FormallyEtale :=
    b.etale_aeval.formallyEtale
  have ha := hfa.existsUnique_algHom_aeval hπ ⟨2, hsq⟩
    (ζ.comp Algebra.TensorProduct.includeLeft) (fun i ↦ v (Fin.castAdd n i))
    (fun i ↦ by simpa [prodCoord] using hv (Fin.castAdd n i))
  have hb := hfb.existsUnique_algHom_aeval hπ ⟨2, hsq⟩
    (ζ.comp Algebra.TensorProduct.includeRight) (fun j ↦ v (Fin.natAdd d j))
    (fun j ↦ by simpa [prodCoord] using hv (Fin.natAdd d j))
  obtain ⟨sa, ⟨hsa, hsa'⟩, hsa_uniq⟩ := ha
  obtain ⟨sb, ⟨hsb, hsb'⟩, hsb_uniq⟩ := hb
  refine ⟨Algebra.TensorProduct.productMap sa sb, ⟨?_, fun i ↦ ?_⟩, fun t ⟨ht, ht'⟩ ↦ ?_⟩
  · refine Algebra.TensorProduct.ext' fun x y ↦ ?_
    have h1 := congrArg (· x) hsa
    have h2 := congrArg (· y) hsb
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply] at h1 h2
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.productMap_apply_tmul]
    rw [map_mul, h1, h2, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
    · simpa [prodCoord] using hsa' i
    · simpa [prodCoord] using hsb' j
  · refine Algebra.TensorProduct.ext ?_ ?_
    · rw [Algebra.TensorProduct.productMap_left]
      refine hsa_uniq _ ⟨?_, fun i ↦ ?_⟩
      · rw [← AlgHom.comp_assoc, ht]
      · simpa [prodCoord] using ht' (Fin.castAdd n i)
    · have h := hsb_uniq (t.comp Algebra.TensorProduct.includeRight) ⟨?_, fun j ↦ ?_⟩
      · ext y
        simpa using congrArg (· y) h
      · ext y
        simpa using congrArg (· (1 ⊗ₜ y)) ht
      · simpa [prodCoord] using ht' (Fin.natAdd d j)

/-- Two maps out of `R_a ⊗[k] R_b` that send the point of the product chart to the same point
are equal. -/
lemma eq_of_map_prodPt_eq {A : CommAlgCat.{u} k} {χ χ' : CommAlgCat.of k (a.R ⊗[k] b.R) ⟶ A}
    (h : (F ⊗ G).map χ.op.op (prodPt a b) = (F ⊗ G).map χ'.op.op (prodPt a b)) : χ = χ' := by
  rw [map_prodPt, map_prodPt] at h
  exact Limits.BinaryCofan.IsColimit.hom_ext (CommAlgCat.binaryCofanIsColimit a.R b.R)
    (a.map_injective (congrArg Prod.fst h)) (b.map_injective (congrArg Prod.snd h))

/-- A point of `F ⊗ G` comes from the point of the product chart exactly when its components lie
in the loci of `a` and `b`. -/
lemma exists_map_prodPt_iff {A : CommAlgCat.{u} k} {p : (F ⊗ G).obj (op (op A))} :
    (∃ χ : CommAlgCat.of k (a.R ⊗[k] b.R) ⟶ A, (F ⊗ G).map χ.op.op (prodPt a b) = p) ↔
      p.1 ∈ a.locus.obj (op (op A)) ∧ p.2 ∈ b.locus.obj (op (op A)) := by
  constructor
  · rintro ⟨χ, rfl⟩
    rw [map_prodPt]
    exact ⟨a.mem_locus_obj_iff.2 ⟨_, rfl⟩, b.mem_locus_obj_iff.2 ⟨_, rfl⟩⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨φ, hφ⟩ := a.mem_locus_obj_iff.1 hx
    obtain ⟨ψ, hψ⟩ := b.mem_locus_obj_iff.1 hy
    obtain ⟨χ, h₁, h₂⟩ : { χ : CommAlgCat.of k (a.R ⊗[k] b.R) ⟶ A //
        tensorInl a b ≫ χ = φ ∧ tensorInr a b ≫ χ = ψ } :=
      Limits.BinaryCofan.IsColimit.desc' (CommAlgCat.binaryCofanIsColimit a.R b.R) φ ψ
    exact ⟨χ, by rw [map_prodPt, h₁, h₂, hφ, hψ]; rfl⟩

/-- The range of the map `h_(R_a ⊗ R_b) ⟶ F ⊗ G` given by the point of the product chart is the
intersection of the preimages of the loci of `a` and `b` under the projections. -/
lemma range_prodPt : Subfunctor.range (yonedaEquiv.symm (prodPt a b)) =
    a.locus.preimage (fst F G) ⊓ b.locus.preimage (snd F G) := by
  ext ⟨⟨A⟩⟩ p
  simp only [Subfunctor.range_obj, Set.mem_range, Subfunctor.min_obj,
    Set.mem_inter_iff, Subfunctor.preimage_obj, Set.mem_preimage]
  exact ⟨fun ⟨χ, hχ⟩ ↦ (exists_map_prodPt_iff a b).1 ⟨χ.unop, hχ⟩,
    fun h ↦ have ⟨χ, hχ⟩ := (exists_map_prodPt_iff a b).2 h; ⟨χ.op, hχ⟩⟩

/-- The product of étale charts `a` of `F` and `b` of `G`: the chart of `F ⊗ G` on `R_a ⊗[k] R_b`
with coordinates `xᵢ ⊗ 1` and `1 ⊗ yⱼ` and point the pair of the images of the points of `a` and
`b`. -/
@[expose] noncomputable def prod : EtaleChart (F ⊗ G) (d + n) where
  R := CommAlgCat.of k (a.R ⊗[k] b.R)
  coord := prodCoord a b
  etale_aeval := etale_aeval_prodCoord a b
  pt := prodPt a b
  isOpenImmersion :=
    ⟨fun _ f f' h ↦ Quiver.Hom.unop_inj (eq_of_map_prodPt_eq a b (χ := f.unop) (χ' := f'.unop) h),
      range_prodPt a b ▸ (a.isOpenSubfunctor_locus.preimage (fst F G)).inf
        (b.isOpenSubfunctor_locus.preimage (snd F G))⟩

/-- The algebra of the product chart is `R_a ⊗[k] R_b`. -/
@[simp]
lemma prod_R : (a.prod b).R = CommAlgCat.of k (a.R ⊗[k] b.R) :=
  rfl

/-- The coordinates of the product chart are those of `a` followed by those of `b`. -/
@[simp]
lemma prod_coord : (a.prod b).coord = prodCoord a b :=
  rfl

/-- The point of the product chart is the pair of the images of the points of `a` and `b`. -/
@[simp]
lemma prod_pt : (a.prod b).pt = prodPt a b :=
  rfl

/-- The image of the point of the product chart along `χ` has the images along the restrictions of
`χ` as components. -/
lemma map_prod_pt {A : CommAlgCat.{u} k} (χ : (a.prod b).R ⟶ A) :
    (F ⊗ G).map χ.op.op (a.prod b).pt =
      (F.map (tensorInl a b ≫ χ).op.op a.pt, G.map (tensorInr a b ≫ χ).op.op b.pt) :=
  map_prodPt a b χ

/-- A point of `F ⊗ G` lies in the locus of the product chart exactly when its components lie in
the loci of `a` and `b`. -/
lemma mem_locus_prod_obj_iff {A : CommAlgCat.{u} k} {p : (F ⊗ G).obj (op (op A))} :
    p ∈ (a.prod b).locus.obj (op (op A)) ↔
      p.1 ∈ a.locus.obj (op (op A)) ∧ p.2 ∈ b.locus.obj (op (op A)) :=
  (mem_locus_obj_iff _).trans (exists_map_prodPt_iff a b)

/-- The two inclusions `R ⟶ R ⊗[k] R` of the algebra `R` of an étale chart are equalized by a map
`χ` out of `R ⊗[k] R` exactly when `χ e` is a unit and `χ` kills `xᵢ ⊗ 1 - 1 ⊗ xᵢ` for every
coordinate `xᵢ`, for a fixed `e ∈ R ⊗[k] R`: `R` is unramified over the polynomial ring of its
coordinates, and `e` lifts the element `Algebra.FormallyUnramified.elem` of `R ⊗ R` over that
polynomial ring. -/
theorem exists_tensorInl_comp_eq_iff (c : EtaleChart F d) :
    ∃ e : c.R ⊗[k] c.R, ∀ {C : CommAlgCat.{u} k} (χ : CommAlgCat.of k (c.R ⊗[k] c.R) ⟶ C),
      tensorInl c c ≫ χ = tensorInr c c ≫ χ ↔
        IsUnit (χ e) ∧ ∀ i, χ (c.coord i ⊗ₜ 1 - 1 ⊗ₜ c.coord i) = 0 := by
  algebraize [(MvPolynomial.aeval (R := k) c.coord).toRingHom]
  have : Algebra.Etale (MvPolynomial (Fin d) k) c.R := RingHom.etale_algebraMap.1 c.etale_aeval
  obtain ⟨T, hT⟩ := TensorProduct.exists_finset
    (Algebra.FormallyUnramified.elem (MvPolynomial (Fin d) k) c.R)
  refine ⟨∑ j ∈ T, j.1 ⊗ₜ[k] j.2, fun {C} χ ↦ ?_⟩
  set p := tensorInl c c ≫ χ
  set q := tensorInr c c ≫ χ
  have htmul (r s : c.R) : χ (r ⊗ₜ s) = p r * q s := by
    rw [← mul_one r, ← one_mul s, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, mul_one, one_mul]
    rfl
  have hsum : χ (∑ j ∈ T, j.1 ⊗ₜ[k] j.2) = ∑ j ∈ T, p j.1 * q j.2 := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ htmul _ _
  have hcoord : (∀ i, χ (c.coord i ⊗ₜ 1 - 1 ⊗ₜ c.coord i) = 0) ↔
      ∀ i, p (c.coord i) = q (c.coord i) := by
    simp only [map_sub, htmul, map_one, mul_one, one_mul, sub_eq_zero]
  rw [hsum, hcoord]
  constructor
  · intro h
    refine ⟨?_, fun i ↦ by rw [h]⟩
    -- For `p = q` the sum is the image under `p` of the product of `elem`, which is `1`.
    have h1 : ∑ j ∈ T, p j.1 * q j.2 = p (Algebra.TensorProduct.lmul' (MvPolynomial (Fin d) k)
        (Algebra.FormallyUnramified.elem (MvPolynomial (Fin d) k) c.R)) := by
      rw [hT, map_sum, map_sum, ← h]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Algebra.TensorProduct.lmul'_apply_tmul, map_mul]
    rw [h1, Algebra.FormallyUnramified.lmul_elem, map_one]
    exact isUnit_one
  · rintro ⟨hu, hc⟩
    -- Equal coordinates make `p` and `q` maps of algebras over the polynomial ring, and the
    -- equalizer idempotent of these maps is the unit `∑ j ∈ T, p j.1 * q j.2`, so it is `1`.
    let : Algebra (MvPolynomial (Fin d) k) C :=
      (MvPolynomial.aeval (R := k) fun i ↦ p (c.coord i)).toRingHom.toAlgebra
    let p' : c.R →ₐ[MvPolynomial (Fin d) k] C :=
      { p.hom.toRingHom with commutes' := fun f ↦ MvPolynomial.comp_aeval_apply _ p.hom f }
    let q' : c.R →ₐ[MvPolynomial (Fin d) k] C :=
      { q.hom.toRingHom with
        commutes' := fun f ↦ (MvPolynomial.comp_aeval_apply _ q.hom f).trans
          (congrArg (MvPolynomial.aeval · f) (funext fun i ↦ (hc i).symm)) }
    have he : Algebra.FormallyUnramified.equalizerIdempotent p' q' = ∑ j ∈ T, p j.1 * q j.2 := by
      rw [Algebra.FormallyUnramified.equalizerIdempotent, hT, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Algebra.TensorProduct.productMap_apply_tmul _ _ _ _
    have h1 := (IsIdempotentElem.iff_eq_one_of_isUnit (he ▸ hu)).1
      (Algebra.FormallyUnramified.isIdempotentElem_equalizerIdempotent p' q')
    have h2 := Algebra.FormallyUnramified.equalizerIdempotent_eq_one_iff.1 h1
    exact CommAlgCat.hom_ext (AlgHom.ext fun s ↦ congrArg (· s) h2)

/-- The two points of `F` given by the point of an étale chart `c` and the two inclusions
`R ⟶ R ⊗[k] R` agree after a map `χ` out of `R ⊗[k] R` exactly when `χ e` is a unit and `χ` kills
`xᵢ ⊗ 1 - 1 ⊗ xᵢ` for every coordinate `xᵢ`, for a fixed `e ∈ R ⊗[k] R`. -/
theorem exists_map_tensorInl_pt_eq_iff (c : EtaleChart F d) :
    ∃ e : c.R ⊗[k] c.R, ∀ {C : CommAlgCat.{u} k} (χ : CommAlgCat.of k (c.R ⊗[k] c.R) ⟶ C),
      F.map (tensorInl c c ≫ χ).op.op c.pt = F.map (tensorInr c c ≫ χ).op.op c.pt ↔
        IsUnit (χ e) ∧ ∀ i, χ (c.coord i ⊗ₜ 1 - 1 ⊗ₜ c.coord i) = 0 := by
  obtain ⟨e, he⟩ := c.exists_tensorInl_comp_eq_iff
  exact ⟨e, fun χ ↦ c.map_injective.eq_iff.trans (he χ)⟩

/-- An étale chart `c` of `F` gives an étale chart `V` of `F ⊗ F` near the diagonal: the point of
`V` is a pair of points `(φ, ψ)` of `c`, the coordinates of `V` are those of `φ` followed by those
of `ψ`, their differences cut out the diagonal, and the locus of `V` contains `(x, x)` for every
point `x` of the locus of `c`. `V` is the restriction of `c.prod c` to the locus where the element
`e` of `TauCeti.FunctorOfPoints.EtaleChart.exists_map_tensorInl_pt_eq_iff` is a unit. -/
theorem exists_chart_near_diagonal (c : EtaleChart F d) :
    ∃ (V : EtaleChart (F ⊗ F) (d + d)) (φ ψ : c.R ⟶ V.R),
      V.pt = ((F.map φ.op.op c.pt, F.map ψ.op.op c.pt) : (F ⊗ F).obj (op (op V.R))) ∧
      (∀ i, V.coord (Fin.castAdd d i) = φ (c.coord i)) ∧
      (∀ i, V.coord (Fin.natAdd d i) = ψ (c.coord i)) ∧
      (opOp _ ⋙ (F ⊗ F)).CutsOutLocus (fun _ p ↦ p.1 = p.2) V.pt
        (fun i ↦ V.coord (Fin.castAdd d i) - V.coord (Fin.natAdd d i)) ∧
      ∀ (K : CommAlgCat.{u} k), ∀ x ∈ c.locus.obj (op (op K)),
        ((x, x) : (F ⊗ F).obj (op (op K))) ∈ V.locus.obj (op (op K)) := by
  obtain ⟨e, he⟩ := c.exists_map_tensorInl_pt_eq_iff
  let e' : (c.prod c).R := e
  let V := (c.prod c).away e' _ ((c.prod c).etale_aeval_away e')
  let l : (c.prod c).R ⟶ V.R := principalLocalizationMap (c.prod c).R e'
  have hl (r : (c.prod c).R) : l r = algebraMap (c.prod c).R (Localization.Away e') r :=
    principalLocalizationMap_apply _ e' r
  -- The images of the coordinates `xᵢ ⊗ 1` and `1 ⊗ xᵢ`.
  have hfst (i : Fin d) : V.coord (Fin.castAdd d i) = (tensorInl c c ≫ l) (c.coord i) :=
    (congrArg (algebraMap (c.prod c).R (Localization.Away e')) (prodCoord_castAdd c c i)).trans
      (hl _).symm
  have hsnd (i : Fin d) : V.coord (Fin.natAdd d i) = (tensorInr c c ≫ l) (c.coord i) :=
    (congrArg (algebraMap (c.prod c).R (Localization.Away e')) (prodCoord_natAdd c c i)).trans
      (hl _).symm
  -- The point of `V` along `α` is the pair of the points of `c` along the two restrictions.
  have hpt {C : CommAlgCat.{u} k} (α : V.R ⟶ C) : (F ⊗ F).map α.op.op V.pt =
      (F.map (tensorInl c c ≫ l ≫ α).op.op c.pt, F.map (tensorInr c c ≫ l ≫ α).op.op c.pt) := by
    have h : V.pt = (F ⊗ F).map l.op.op (c.prod c).pt := rfl
    rw [h, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
    exact map_prod_pt c c (l ≫ α)
  have hdiff (i : Fin d) : V.coord (Fin.castAdd d i) - V.coord (Fin.natAdd d i) =
      l (c.coord i ⊗ₜ 1 - 1 ⊗ₜ c.coord i) := by
    rw [hfst, hsnd]
    exact (map_sub l.hom (c.coord i ⊗ₜ 1) (1 ⊗ₜ c.coord i)).symm
  refine ⟨V, tensorInl c c ≫ l, tensorInr c c ≫ l, ?_, hfst, hsnd, ?_, fun K x hx ↦ ?_⟩
  · exact map_prod_pt c c l
  · refine Functor.cutsOutLocus_iff.2 fun C α ↦ ?_
    change _ ↔ ((F ⊗ F).map α.op.op V.pt).1 = ((F ⊗ F).map α.op.op V.pt).2
    rw [hpt]
    refine Iff.trans ?_
      ((he (l ≫ α)).trans (and_iff_right (isUnit_principalLocalizationMap_comp_apply e' α))).symm
    refine forall_congr' fun i ↦ ?_
    rw [hdiff]
    rfl
  · -- `(x, x)` comes from a map `χ` out of `R ⊗[k] R` equalizing the two inclusions, so `χ e` is a
    -- unit.
    obtain ⟨χ, hχ⟩ := (exists_map_prodPt_iff c c (p := (x, x))).2 ⟨hx, hx⟩
    rw [map_prodPt] at hχ
    have hu := ((he χ).1 ((congrArg Prod.fst hχ).trans (congrArg Prod.snd hχ).symm)).1
    exact ((c.prod c).mem_locus_away_obj_iff e' _ _).2 ⟨χ, hu, (map_prodPt c c χ).trans hχ⟩

end EtaleChart

end TauCeti.FunctorOfPoints
