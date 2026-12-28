/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.AlgebraicGeometry.AffineSpace.Expand
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Flat.Degree
import TauCeti.AlgebraicGeometry.Cover.Open
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.Data.Fin.Rev

/-!
# Coordinate powers on the projective line

The coordinate power of exponent `n` acts on each standard chart by `x ↦ x ^ n`.
For `n > 0`, each chart pulls back to itself in a Cartesian square, and the map is finite
flat of rank `n`. The zero power factors through the section `[1 : 1]` in the chart overlap.

Over a domain `R` and for `n > 0`, the coordinate power is surjective, hence dominant. Its
pullback of rational functions sends the rational coordinate `X₁ / X₀` to its `n`-th power
(`functionFieldMap_coordinatePower_coordinateFunction`), and the function field of `ℙ¹_R` has
degree `n` over the pulled-back subfield (`finrank_fieldRange_functionFieldMap_coordinatePower`).
For `n = 2` this is the squaring map of `ℙ¹`, of degree `2`. Conversely, a dominant
`R`-endomorphism of `ℙ¹_R` is the `n`-th coordinate power exactly when it pulls `X₁ / X₀` back to
its `n`-th power (`eq_coordinatePower_iff`).
-/

public section

open CategoryTheory CategoryTheory.Limits HomogeneousLocalization Polynomial

namespace TauCeti.AlgebraicGeometry.projectiveLine

open _root_.AlgebraicGeometry

universe u

variable (R : Type u) [CommRing R]

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)

private noncomputable def powerOnChart (n : ℕ) (i : Fin 2) :
    Spec (.of (Away 𝒜 (coord R i))) ⟶ projectiveLine R :=
  polynomialPoint R (algebraMap R _) i (((awayEquivPolynomial R i).symm X) ^ n)

private theorem powerOnChart_glue (n : ℕ) (i j : Fin 2) :
    pullback.fst (awayι R i) (awayι R j) ≫ powerOnChart R n i =
      pullback.snd (awayι R i) (awayι R j) ≫ powerOnChart R n j := by
  have glue : pullback.fst (awayι R 0) (awayι R 1) ≫ powerOnChart R n 0 =
      pullback.snd (awayι R 0) (awayι R 1) ≫ powerOnChart R n 1 := by
    apply Proj.pullback_fst_awayι_comp_eq_snd_comp (coord_mem R 0) one_pos
      (coord_mem R 1) one_pos
    let s := awayMap 𝒜 (coord_mem R 1) (rfl : coord R 0 * coord R 1 = _)
    let t := awayMap 𝒜 (coord_mem R 0) (mul_comm (coord R 0) (coord R 1))
    have hs : s.comp (algebraMap R _) = algebraMap R _ :=
      RingHom.ext (awayMap_algebraMap (coord_mem R 1) rfl)
    have ht : t.comp (algebraMap R _) = algebraMap R _ :=
      RingHom.ext (awayMap_algebraMap (coord_mem R 0) (mul_comm _ _))
    have hprod : s ((awayEquivPolynomial R 0).symm X) *
        t ((awayEquivPolynomial R 1).symm X) = 1 := coordinateFractions_mul R
    have hpow : s ((awayEquivPolynomial R 0).symm X) ^ n *
        t ((awayEquivPolynomial R 1).symm X) ^ n = 1 := by
      simpa only [mul_pow, one_pow] using congrArg (fun x ↦ x ^ n) hprod
    have hrev : (0 : Fin 2).rev = 1 := by decide
    -- Use the named overlap maps so the coefficient homomorphisms match `hs` and `ht`.
    change Spec.map (CommRingCat.ofHom s) ≫ powerOnChart R n 0 =
      Spec.map (CommRingCat.ofHom t) ≫ powerOnChart R n 1
    simpa only [powerOnChart, SpecMap_polynomialPoint, map_pow, hs, ht, hrev] using
      polynomialPoint_rev_of_mul_eq_one R (algebraMap R _) 0 hpow
  have glueSymm : pullback.fst (awayι R 1) (awayι R 0) ≫ powerOnChart R n 1 =
      pullback.snd (awayι R 1) (awayι R 0) ≫ powerOnChart R n 0 := by
    apply (cancel_epi (pullbackSymmetry (awayι R 0) (awayι R 1)).hom).mp
    simpa only [pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc]
      using glue.symm
  fin_cases i <;> fin_cases j
  · exact congrArg (· ≫ powerOnChart R n 0)
      ((cancel_mono (awayι R 0)).mp pullback.condition)
  · exact glue
  · exact glueSymm
  · exact congrArg (· ≫ powerOnChart R n 1)
      ((cancel_mono (awayι R 1)).mp pullback.condition)

/-- The coordinate power endomorphism `[x₀ : x₁] ↦ [x₀ ^ n : x₁ ^ n]`. -/
noncomputable def coordinatePower (n : ℕ) : projectiveLine R ⟶ projectiveLine R :=
  (standardCover R).glueMorphisms (powerOnChart R n) (powerOnChart_glue R n)

/-- On a standard affine chart the coordinate power endomorphism is polynomial expansion. -/
@[reassoc (attr := simp)]
theorem polynomialChartι_comp_coordinatePower (i : Fin 2) (n : ℕ) :
    polynomialChartι R i ≫ coordinatePower R n =
      Spec.map (CommRingCat.ofHom (Polynomial.expand R n).toRingHom) ≫ polynomialChartι R i := by
  have h : awayι R i ≫ coordinatePower R n = powerOnChart R n i := by
    refine (congrArg (· ≫ coordinatePower R n) (standardCover_f R i).symm).trans ?_
    exact
      (standardCover R).ι_glueMorphisms (powerOnChart R n) (powerOnChart_glue R n) i
  have hbase : (awayEquivPolynomial R i).toRingHom.comp (algebraMap R _) = Polynomial.C := by
    apply RingHom.ext
    intro r
    exact (awayEquivPolynomial R i).commutes r
  have hX := (awayEquivPolynomial R i).apply_symm_apply X
  calc
    _ = Spec.map (CommRingCat.ofHom (awayEquivPolynomial R i).toRingHom) ≫ powerOnChart R n i := by
      rw [polynomialChartι_def, RingEquiv.toCommRingCatIso_hom, Category.assoc, h,
        RingEquiv.toRingHom_eq_coe]
    _ = polynomialPoint R Polynomial.C i (X ^ n) := by
      rw [powerOnChart, SpecMap_polynomialPoint, map_pow, hbase]
      exact congrArg (polynomialPoint R Polynomial.C i) (congrArg (· ^ n) hX)
    _ = _ := by
      have hring : Polynomial.eval₂RingHom Polynomial.C ((X : R[X]) ^ n) =
          (Polynomial.expand R n).toRingHom := by
        apply RingHom.ext
        intro p
        rw [Polynomial.coe_eval₂RingHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.coe_expand]
      rw [polynomialPoint_def, hring]

/-- Applying the coordinate power to a polynomial chart point raises its affine coordinate
to the same power. -/
@[reassoc (attr := simp)]
theorem polynomialPoint_comp_coordinatePower {A : Type u} [CommRing A] (f : R →+* A) (i : Fin 2)
    (a : A) (n : ℕ) :
    polynomialPoint R f i a ≫ coordinatePower R n = polynomialPoint R f i (a ^ n) := by
  simp only [polynomialPoint_def, Category.assoc, polynomialChartι_comp_coordinatePower,
    ← Spec.map_comp_assoc]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    Polynomial.coe_eval₂RingHom]
  calc
    -- The bundled ring map of expansion evaluates by its underlying algebra map.
    _ = Polynomial.eval₂ f a (Polynomial.expand R n (p : R[X])) := rfl
    _ = _ := by
      rw [Polynomial.expand_eq_comp_X_pow, Polynomial.eval₂_comp,
        Polynomial.eval₂_pow, Polynomial.eval₂_X]

/-- A positive coordinate power pulls each polynomial chart back to itself. -/
@[simp]
theorem coordinatePower_preimage_opensRange_polynomialChartι (i : Fin 2) {n : ℕ}
    (hn : 0 < n) :
    coordinatePower R n ⁻¹ᵁ (polynomialChartι R i).opensRange =
      (polynomialChartι R i).opensRange := by
  have chart (j : Fin 2) :
      polynomialChartι R j ⁻¹ᵁ (coordinatePower R n ⁻¹ᵁ (polynomialChartι R i).opensRange) =
        polynomialChartι R j ⁻¹ᵁ (polynomialChartι R i).opensRange := by
    rw [← Scheme.Hom.comp_preimage, polynomialChartι_comp_coordinatePower,
      Scheme.Hom.comp_preimage]
    rcases Fin.fin_two_eq_or_eq_rev j i with rfl | rfl
    · rw [Scheme.Hom.preimage_opensRange, Scheme.Hom.preimage_top]
    · rw [opensRange_polynomialChartι, polynomialChartι_preimage_basicOpen_rev,
        SpecMap_preimage_basicOpen, CommRingCat.ofHom_apply]
      exact (congrArg PrimeSpectrum.basicOpen (Polynomial.expand_X (R := R) (p := n))).trans
        (PrimeSpectrum.basicOpen_pow _ _ hn)
  refine SetLike.ext fun x ↦ ?_
  obtain ⟨j, q, rfl⟩ := exists_eq_polynomialChartι R x
  simpa only [Scheme.Hom.mem_preimage] using
    SetLike.ext_iff.mp (chart j) q

/-- For a positive exponent the square over either standard target chart is Cartesian, with
top map the spectrum of polynomial expansion. -/
theorem isPullback_polynomialChartι_coordinatePower (i : Fin 2) {n : ℕ} (hn : 0 < n) :
    IsPullback (Spec.map (CommRingCat.ofHom (Polynomial.expand R n).toRingHom))
      (polynomialChartι R i) (polynomialChartι R i) (coordinatePower R n) :=
  IsOpenImmersion.isPullback _ _ _ _ (polynomialChartι_comp_coordinatePower R i n)
    (coordinatePower_preimage_opensRange_polynomialChartι R i hn)

/-- The coordinate power endomorphism is a morphism over the coefficient ring. -/
instance (n : ℕ) : (coordinatePower R n).IsOver (Spec (.of R)) where
  comp_over := by
    have h (i : Fin 2) :
        polynomialChartι R i ≫ coordinatePower R n ≫ (projectiveLine R ↘ Spec (.of R)) =
          polynomialChartι R i ≫ (projectiveLine R ↘ Spec (.of R)) := by
      rw [polynomialChartι_comp_coordinatePower_assoc, polynomialChartι_over, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      exact RingHom.ext (Polynomial.expand_C (R := R) (p := n))
    exact hom_ext_polynomialChartι R h

/-- The first power is the identity on the projective line. -/
@[simp]
theorem coordinatePower_one : coordinatePower R 1 = 𝟙 (projectiveLine R) := by
  have h (i : Fin 2) :
      polynomialChartι R i ≫ coordinatePower R 1 = polynomialChartι R i ≫ 𝟙 _ := by
    have hid : CommRingCat.ofHom (Polynomial.expand R 1).toRingHom = 𝟙 (CommRingCat.of R[X]) :=
      CommRingCat.hom_ext (RingHom.ext Polynomial.expand_one)
    rw [polynomialChartι_comp_coordinatePower, hid, Spec.map_id, Category.id_comp, Category.comp_id]
  exact hom_ext_polynomialChartι R h

/-- The zeroth power is the constant morphism to the section with coordinates `[1 : 1]`. -/
@[simp]
theorem coordinatePower_zero :
    coordinatePower R 0 =
      (projectiveLine R ↘ Spec (.of R)) ≫ polynomialPoint R (RingHom.id R) 0 1 := by
  have h (i : Fin 2) :
      polynomialChartι R i ≫ coordinatePower R 0 =
        polynomialChartι R i ≫ (projectiveLine R ↘ Spec (.of R)) ≫
          polynomialPoint R (RingHom.id R) 0 1 := by
    rw [polynomialChartι_over_assoc, SpecMap_polynomialPoint, RingHom.comp_id, map_one]
    calc
      _ = polynomialPoint R Polynomial.C i 1 := by
        rw [← polynomialPoint_X, polynomialPoint_comp_coordinatePower, pow_zero]
      _ = _ := polynomialPoint_one_eq R Polynomial.C i 0
  exact hom_ext_polynomialChartι R h

local notation "chart" i => Proj.basicOpen 𝒜 (coord R i)

/-- A positive coordinate power pulls each standard projective chart back to itself. -/
@[simp]
theorem coordinatePower_preimage_basicOpen_coord (i : Fin 2) {n : ℕ} (hn : 0 < n) :
    (coordinatePower R n) ⁻¹ᵁ (chart i) = chart i := by
  simpa only [opensRange_polynomialChartι] using
    coordinatePower_preimage_opensRange_polynomialChartι R i hn

/-- The constant coordinate power lands in both standard charts. -/
theorem coordinatePower_zero_preimage_basicOpen_coord (i : Fin 2) :
    (coordinatePower R 0) ⁻¹ᵁ (chart i) = ⊤ := by
  have hpoint : polynomialPoint R (RingHom.id R) 0 1 =
      polynomialPoint R (RingHom.id R) i 1 := polynomialPoint_one_eq R (RingHom.id R) 0 i
  rw [coordinatePower_zero, hpoint, polynomialPoint_def, Scheme.Hom.comp_preimage,
    Scheme.Hom.comp_preimage, ← opensRange_polynomialChartι, Scheme.Hom.preimage_opensRange,
    Scheme.Hom.preimage_top, Scheme.Hom.preimage_top]

/-- Every coordinate power maps a standard chart into itself. -/
theorem basicOpen_coord_le_preimage_coordinatePower (i : Fin 2) (n : ℕ) :
    (chart i) ≤ (coordinatePower R n) ⁻¹ᵁ (chart i) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [coordinatePower_zero_preimage_basicOpen_coord]
    exact le_top
  · rw [coordinatePower_preimage_basicOpen_coord R i hn]

/-- A coordinate power pulls the affine coordinate back to its corresponding power. -/
theorem coordinatePower_appLE_affineCoordinate (i : Fin 2) (n : ℕ) :
    (coordinatePower R n).appLE (chart i) (chart i)
        (basicOpen_coord_le_preimage_coordinatePower R i n) (affineCoordinate R i) =
      affineCoordinate R i ^ n := by
  let h := basicOpen_coord_le_preimage_coordinatePower R i n
  let c := polynomialChartι R i
  let e := top_le_polynomialChartι_preimage_basicOpen_coord R i
  let φ := CommRingCat.ofHom (Polynomial.expand R n).toRingHom
  have h' : ⊤ ≤ (c ≫ coordinatePower R n) ⁻¹ᵁ (chart i) := by
    rw [Scheme.Hom.comp_preimage]
    exact e.trans (c.preimage_mono h)
  have hΓ := c.appLE_ΓSpecIso_hom_naturality φ
    (polynomialChartι_comp_coordinatePower R i n) e h'
  rw [← Scheme.Hom.appLE_comp_appLE c (coordinatePower R n) (chart i) (chart i) ⊤ h e] at hΓ
  have hIsoLE : IsIso (c.appLE (chart i) ⊤ e) := by
    have himg : c ''ᵁ ⊤ = chart i :=
      c.image_top_eq_opensRange.trans (opensRange_polynomialChartι R i)
    apply (c.appLE_congr (Scheme.Hom.preimage_image_eq c ⊤).ge himg rfl
      (fun g ↦ IsIso g)).mp
    rw [← Scheme.Hom.appIso_hom']
    infer_instance
  apply (ConcreteCategory.bijective_of_isIso (c.appLE _ ⊤ e)).injective
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).hom).injective
  let a := affineCoordinate R i
  let E := (Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).hom
  have hx : E (c.appLE (chart i) ⊤ e a) = Polynomial.X :=
    polynomialChartι_appLE_affineCoordinate R i
  have hv : E (c.appLE (chart i) ⊤ e ((coordinatePower R n).appLE (chart i) (chart i) h a)) =
      φ (E (c.appLE (chart i) ⊤ e a)) := ConcreteCategory.congr_hom hΓ a
  have hp : E (c.appLE (chart i) ⊤ e (a ^ n)) = Polynomial.X ^ n := by
    rw [map_pow, map_pow, hx]
  exact hv.trans ((congrArg φ hx).trans ((Polynomial.expand_X (R := R) n).trans hp.symm))

/-- The pullback of a restricted affine coordinate is the corresponding restricted power. -/
theorem coordinatePower_app_restrict_affineCoordinate {n : ℕ} (hn : 0 < n)
    (i : Fin 2) (V : (projectiveLine R).Opens) (hi : V ≤ chart i) :
    (coordinatePower R n).app V
        ((projectiveLine R).presheaf.map (homOfLE hi).op (affineCoordinate R i)) =
      ((projectiveLine R).presheaf.map
        (homOfLE (((coordinatePower R n).preimage_mono hi).trans
          (coordinatePower_preimage_basicOpen_coord R i hn).le)).op
        (affineCoordinate R i)) ^ n := by
  let f := coordinatePower R n
  let e := basicOpen_coord_le_preimage_coordinatePower R i n
  have E : f ⁻¹ᵁ V ≤ (chart i) :=
    (f.preimage_mono hi).trans (coordinatePower_preimage_basicOpen_coord R i hn).le
  calc
    _ = f.appLE (chart i) (f ⁻¹ᵁ V) (f.preimage_mono hi) (affineCoordinate R i) := by
      rw [f.app_eq_appLE, ← CommRingCat.comp_apply, f.map_appLE]
    _ = ((projectiveLine R).presheaf.map (homOfLE E).op)
          (f.appLE (chart i) (chart i) e (affineCoordinate R i)) := by
      rw [← CommRingCat.comp_apply, f.appLE_map]
    _ = _ := by rw [coordinatePower_appLE_affineCoordinate, map_pow]

/-- Every positive coordinate power fixes the infinity section. -/
@[reassoc (attr := simp)]
theorem infinitySection_comp_coordinatePower {n : ℕ} (hn : 0 < n) :
    infinitySection R ≫ coordinatePower R n = infinitySection R := by
  rw [← polynomialPoint_zero, polynomialPoint_comp_coordinatePower, zero_pow hn.ne']

/-- The coordinate power endomorphism commutes with extension of the coefficient ring. -/
@[reassoc]
theorem coordinatePower_comp_baseChangeProjection (S : Type u) [CommRing S] [Algebra R S]
    (n : ℕ) :
    coordinatePower S n ≫ baseChangeProjection R S =
      baseChangeProjection R S ≫ coordinatePower R n := by
  have h (i : Fin 2) :
      polynomialChartι S i ≫ coordinatePower S n ≫ baseChangeProjection R S =
        polynomialChartι S i ≫ baseChangeProjection R S ≫ coordinatePower R n := by
    simp only [polynomialChartι_comp_coordinatePower_assoc, polynomialChartι_comp_coordinatePower,
      polynomialChartι_comp_baseChangeProjection_assoc, polynomialChartι_comp_baseChangeProjection,
      ← Spec.map_comp_assoc]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext fun _ ↦ Polynomial.map_expand.symm)
  exact hom_ext_polynomialChartι S h

/-- Extension of the coefficient ring gives a Cartesian square for the coordinate power. -/
theorem isPullback_coordinatePower_baseChangeProjection (S : Type u) [CommRing S] [Algebra R S]
    (n : ℕ) :
    IsPullback (coordinatePower S n) (baseChangeProjection R S) (baseChangeProjection R S)
      (coordinatePower R n) := by
  refine IsPullback.of_right ?_ (coordinatePower_comp_baseChangeProjection R S n)
    (isPullback_baseChangeProjection R S).flip
  simpa only [comp_over (coordinatePower R n) (Spec (.of R)),
    comp_over (coordinatePower S n) (Spec (.of S))] using
    (isPullback_baseChangeProjection R S).flip

/-- Composing the coordinate powers of exponents `m` and `n` gives the power of exponent
`m * n`. -/
@[reassoc (attr := simp)]
theorem coordinatePower_comp (m n : ℕ) :
    coordinatePower R m ≫ coordinatePower R n = coordinatePower R (m * n) := by
  have h (i : Fin 2) :
      polynomialChartι R i ≫ coordinatePower R m ≫ coordinatePower R n =
        polynomialChartι R i ≫ coordinatePower R (m * n) := by
    simp only [polynomialChartι_comp_coordinatePower_assoc, polynomialChartι_comp_coordinatePower,
      ← Spec.map_comp_assoc]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext (Polynomial.expand_expand m n))
  exact hom_ext_polynomialChartι R h

/-- A positive coordinate power satisfies any target-local morphism property satisfied by
the corresponding polynomial power map on the affine line. -/
theorem morphismProperty_coordinatePower {n : ℕ} (hn : 0 < n)
    (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    (h : P (Spec.map (CommRingCat.ofHom (Polynomial.expand R n).toRingHom))) :
    P (coordinatePower R n) := by
  exact (polynomialCover R).of_forall_isPullback P fun i ↦
    ⟨_, polynomialChartι R i, Spec.map (CommRingCat.ofHom (Polynomial.expand R n).toRingHom),
      (isPullback_polynomialChartι_coordinatePower R i hn).flip, h⟩

/-- A positive coordinate power of the projective line is finite. -/
instance isFinite_coordinatePower {n : ℕ} [NeZero n] : IsFinite (coordinatePower R n) :=
  morphismProperty_coordinatePower R (Nat.pos_of_neZero n) @IsFinite
    (isFinite_SpecMap_polynomialExpand R n)

/-- A positive coordinate power of the projective line is flat. -/
instance flat_coordinatePower {n : ℕ} [NeZero n] : Flat (coordinatePower R n) := by
  have : IsZariskiLocalAtTarget @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @Flat.{u} (Q := @RingHom.Flat)
  exact morphismProperty_coordinatePower R (Nat.pos_of_neZero n) @Flat
    (flat_SpecMap_polynomialExpand R n)

/-- At every target point, a positive coordinate power has rank equal to its exponent. -/
@[simp]
theorem finrank_coordinatePower {n : ℕ} [NeZero n] (x : projectiveLine R) :
    (coordinatePower R n).finrank x = n := by
  obtain ⟨i, q, rfl⟩ := exists_eq_polynomialChartι R x
  rw [← Scheme.Hom.finrank_of_isPullback _ _ _ _
    (isPullback_polynomialChartι_coordinatePower R i (Nat.pos_of_neZero n)).flip q]
  exact finrank_SpecMap_polynomialExpand R n q

/-- Positive coordinate powers are surjective, including in positive characteristic. -/
instance surjective_coordinatePower {n : ℕ} [NeZero n] : Surjective (coordinatePower R n) := by
  apply ((coordinatePower R n).one_le_finrank_iff_surjective).mp
  intro x
  exact (finrank_coordinatePower R (n := n) x).symm ▸ Nat.succ_le_of_lt (Nat.pos_of_neZero n)

/-! ### Pullback of rational functions -/

section FunctionField

variable [IsDomain R]

/-- **A positive coordinate power pulls the affine coordinate back to its power**: the pullback
of rational functions along the `n`-th coordinate power sends the rational coordinate `X₁ / X₀`
of `ℙ¹_R` to its `n`-th power. -/
@[simp]
theorem functionFieldMap_coordinatePower_coordinateFunction (n : ℕ) [NeZero n] :
    (coordinatePower R n).functionFieldMap (coordinateFunction R) = coordinateFunction R ^ n := by
  rw [← germToFunctionField_affineCoordinate_zero, ← CommRingCat.comp_apply,
    ← Scheme.Hom.appLE_germToFunctionField _ _ _
      (basicOpen_coord_le_preimage_coordinatePower R 0 n),
    CommRingCat.comp_apply, coordinatePower_appLE_affineCoordinate, map_pow]

/-- **The degree of a positive coordinate power is its exponent**: the function field of `ℙ¹_R`
has degree `n` over its pullback along the `n`-th coordinate power, which is the subfield
generated over `R` by the `n`-th power of the rational coordinate. -/
@[simp]
theorem finrank_fieldRange_functionFieldMap_coordinatePower (n : ℕ) [NeZero n] :
    Module.finrank (coordinatePower R n).functionFieldMap.hom.fieldRange
      (projectiveLine R).functionField = n := by
  rw [← (coordinatePower R n).finrank_eq_finrank_fieldRange_functionFieldMap
    (genericPoint (projectiveLine R)), finrank_coordinatePower]

/-- **A coordinate power is determined by its pullback of the rational coordinate**: for `n > 0`,
a dominant `R`-endomorphism of `ℙ¹_R` is the `n`-th coordinate power exactly when it pulls the
rational coordinate `X₁ / X₀` back to its `n`-th power. -/
theorem eq_coordinatePower_iff (n : ℕ) [NeZero n] (f : projectiveLine R ⟶ projectiveLine R)
    [f.IsOver (Spec (.of R))] [IsDominant f] :
    f = coordinatePower R n ↔
      f.functionFieldMap (coordinateFunction R) = coordinateFunction R ^ n := by
  refine ⟨fun h ↦ h ▸ functionFieldMap_coordinatePower_coordinateFunction R n, fun h ↦ ?_⟩
  have hmaps : f.functionFieldAlgHom R = (coordinatePower R n).functionFieldAlgHom R :=
    algHom_ext R (by simpa using h)
  refine Scheme.Hom.ext_of_functionFieldMap_eq (Spec (.of R)) (CommRingCat.hom_ext ?_)
  exact RingHom.ext fun a ↦ by simpa using DFunLike.congr_fun hmaps a

end FunctionField

end TauCeti.AlgebraicGeometry.projectiveLine
