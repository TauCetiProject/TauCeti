/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Quotient
public import TauCeti.Algebra.Homology.Adjunction
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# The reduction of a complex of modules modulo a ring element

Let `R` be a commutative ring, `r ∈ R` and `K` a homological complex of `R`-modules. The complex
`K / r K` has terms `QuotSMulTop r (K.X i) = K.X i ⧸ r K.X i` and the differential induced by that
of `K`. When `r` is a nonzerodivisor of `R` acting injectively on the terms of `K`, these terms
have no higher `Tor` against `R ⧸ (r)`, so `K / r K` models the derived reduction
`K ⊗^L R ⧸ (r)`; this is how it enters the Bockstein description of the reduction modulo `r` of a
décalage.

When the terms of `K` have no `r₂`-torsion, multiplication by `r₂` and the projection form a short
exact sequence `0 ⟶ K / r₁ K ⟶ K / r₁ r₂ K ⟶ K / r₂ K ⟶ 0`. For `r₁ = r₂ = r` its connecting
maps are the Bockstein maps of `K` modulo `r`.

The reduction of `K` modulo `r` is also the degreewise extension of scalars along `R → R ⧸ (r)`. In
this form the projection is the unit of the degreewise adjunction between extension and restriction
of scalars, and when `r` acts injectively on the terms of `K` it forms a short exact sequence with
multiplication by `r` on `K`.

This is the analogue, for complexes of modules over a commutative ring, of
`HomologicalComplex.quotSMulTop` for complexes of abelian groups and a natural number.

## Main definitions

* `HomologicalComplex.moduleCatQuotSMulTop K r`: the complex `K / r K`.
* `HomologicalComplex.moduleCatToQuotSMulTop K r`: the projection `K ⟶ K / r K`.
* `HomologicalComplex.moduleCatQuotSMulTopDesc`: the chain map out of `K / r K` induced by a chain
  map out of `K` killing `r K`.
* `HomologicalComplex.moduleCatQuotSMulTopMap`: the chain map `K / r K ⟶ L / r L` induced by a
  chain map `K ⟶ L`.
* `HomologicalComplex.moduleCatQuotSMulTopShortComplex`: the sequence
  `K / r₁ K ⟶ K / r₁ r₂ K ⟶ K / r₂ K`.

## Main results

* `HomologicalComplex.le_annihilator_homology_moduleCatQuotSMulTop_iff`: an ideal `I` kills the
  homology of `K / r K` iff it multiplies the cycles into the boundaries of the induced maps.
* `HomologicalComplex.homologyπ_moduleCatQuotSMulTop_eq_zero_iff`: the class in the homology of
  `K / r K` of a cycle that is the reduction of `w` vanishes iff `w` is a boundary plus a multiple
  of `r`.
* `HomologicalComplex.moduleCatQuotSMulTopShortComplex_shortExact`: it is short exact when the
  terms of `K` have no `r₂`-torsion.
* `HomologicalComplex.shortExact_smul_id_extendRestrictScalarsAdj_mk_unit_app`: when `r` acts
  injectively on the terms of `K`, multiplication by `r` on `K` and the unit of the degreewise
  extension and restriction of scalars along `R → R ⧸ (r)` form a short exact sequence.
-/

public section

open CategoryTheory

universe v u

namespace HomologicalComplex

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{v} R) c) (r : R)

-- Exposed, so that in other modules the terms and differentials of `K / r K` are by definition
-- the quotients `QuotSMulTop r (K.X i)` and the maps induced on them.
/-- The reduction `K / r K` of a complex of `R`-modules modulo `r ∈ R`: its terms are
`QuotSMulTop r (K.X i) = K.X i ⧸ r K.X i`, with the differential induced by that of `K`. -/
@[expose] noncomputable def moduleCatQuotSMulTop : HomologicalComplex (ModuleCat.{v} R) c where
  X i := ModuleCat.of R (QuotSMulTop r (K.X i))
  d i j := ModuleCat.ofHom (QuotSMulTop.map r (K.d i j).hom)
  shape i j h := by
    ext x
    simp [K.shape i j h]
  d_comp_d' i j k _ _ := by
    ext x
    simp [QuotSMulTop.map_apply_mk, d_comp_d_apply]

/-- The projection `K ⟶ K / r K`. -/
noncomputable def moduleCatToQuotSMulTop : K ⟶ K.moduleCatQuotSMulTop r where
  f _ := ModuleCat.ofHom (Submodule.mkQ _)
  comm' _ _ _ := by
    ext x
    exact (QuotSMulTop.map_apply_mk _ _ x).symm

variable {K r}

/-- The differential of `K / r K` is the map induced on the quotients `QuotSMulTop r` by that of
`K`. -/
lemma moduleCatQuotSMulTop_d (i j : ι) :
    (K.moduleCatQuotSMulTop r).d i j = ModuleCat.ofHom (QuotSMulTop.map r (K.d i j).hom) :=
  (rfl)

variable (K r) in
/-- An ideal `I` kills the homology in degree `i` of `K / r K` iff it multiplies the cycles into
the boundaries of the maps induced on the quotients `QuotSMulTop r`. -/
theorem le_annihilator_homology_moduleCatQuotSMulTop_iff (I : Ideal R) (i : ι) :
    I ≤ Module.annihilator R ((K.moduleCatQuotSMulTop r).homology i) ↔
      I • LinearMap.ker (QuotSMulTop.map r (K.d i (c.next i)).hom) ≤
        LinearMap.range (QuotSMulTop.map r (K.d (c.prev i) i).hom) := by
  rw [le_annihilator_homology_iff, K.moduleCatQuotSMulTop_d, K.moduleCatQuotSMulTop_d]
  rfl

/-- The projection `K ⟶ K / r K` sends `x` to its class in `QuotSMulTop r (K.X i)`. -/
lemma moduleCatToQuotSMulTop_f_apply {i : ι} (x : K.X i) :
    (K.moduleCatToQuotSMulTop r).f i x = Submodule.Quotient.mk x :=
  (rfl)

/-- The differential of `K / r K` on the class of `x` is the class of `d x`. -/
@[simp]
lemma moduleCatQuotSMulTop_d_moduleCatToQuotSMulTop_f_apply {i j : ι} (x : K.X i) :
    (K.moduleCatQuotSMulTop r).d i j ((K.moduleCatToQuotSMulTop r).f i x) =
      (K.moduleCatToQuotSMulTop r).f j (K.d i j x) :=
  QuotSMulTop.map_apply_mk _ _ x

variable (K r) in
/-- The projection `K.X i → (K / r K).X i` is surjective. -/
lemma moduleCatToQuotSMulTop_f_surjective (i : ι) :
    Function.Surjective ((K.moduleCatToQuotSMulTop r).f i) :=
  Submodule.mkQ_surjective _

/-- The class of `x` in `K / r K` vanishes iff `x` is a multiple of `r`. -/
@[simp]
lemma moduleCatToQuotSMulTop_f_apply_eq_zero_iff {i : ι} {x : K.X i} :
    (K.moduleCatToQuotSMulTop r).f i x = 0 ↔ ∃ y, r • y = x :=
  (Submodule.Quotient.mk_eq_zero _).trans <|
    (Submodule.mem_smul_pointwise_iff_exists _ _ _).trans (by simp)

/-- Two elements have the same class in `K / r K` iff their difference is a multiple of `r`. -/
lemma moduleCatToQuotSMulTop_f_apply_eq_iff {i : ι} {x y : K.X i} :
    (K.moduleCatToQuotSMulTop r).f i x = (K.moduleCatToQuotSMulTop r).f i y ↔
      ∃ z, r • z = x - y := by
  rw [← sub_eq_zero, ← map_sub, moduleCatToQuotSMulTop_f_apply_eq_zero_iff]

/-- The terms of `K / r K` are killed by `r`. -/
@[simp]
lemma smul_moduleCatToQuotSMulTop_f_apply {i : ι} (x : K.X i) :
    r • (K.moduleCatToQuotSMulTop r).f i x = 0 := by
  rw [← map_smul, moduleCatToQuotSMulTop_f_apply_eq_zero_iff]
  exact ⟨x, rfl⟩

/-- If `s` acts injectively on `K.X i / r K.X i`, then an element of `K.X i` that `s` carries to a
multiple of `r` is a multiple of `r`. -/
lemma exists_smul_eq_of_smul_eq_smul {i : ι} {s : R}
    (h : IsSMulRegular ((K.moduleCatQuotSMulTop r).X i) s) {x y : K.X i} (hxy : s • x = r • y) :
    ∃ z, r • z = x :=
  moduleCatToQuotSMulTop_f_apply_eq_zero_iff.1 <| h <| by
    simp only [← map_smul, hxy, smul_zero]
    rw [map_smul, smul_moduleCatToQuotSMulTop_f_apply]

/-- Chain maps out of `K / r K` are determined by their composites with the projection. -/
lemma moduleCatQuotSMulTop_hom_ext {L : HomologicalComplex (ModuleCat.{v} R) c}
    {φ ψ : K.moduleCatQuotSMulTop r ⟶ L}
    (h : K.moduleCatToQuotSMulTop r ≫ φ = K.moduleCatToQuotSMulTop r ≫ ψ) : φ = ψ := by
  ext i y
  obtain ⟨x, rfl⟩ := K.moduleCatToQuotSMulTop_f_surjective r i y
  exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h i) x

/-- A cycle of `K / r K` of degree `n` is the class of an element `w` whose differential to any
degree `m` is a multiple of `r`. -/
lemma exists_moduleCatToQuotSMulTop_eq_iCycles {n : ι} (m : ι)
    (z : (K.moduleCatQuotSMulTop r).cycles n) :
    ∃ w, (K.moduleCatToQuotSMulTop r).f n w = (K.moduleCatQuotSMulTop r).iCycles n z ∧
      ∃ t, r • t = K.d n m w := by
  obtain ⟨w, hw⟩ := K.moduleCatToQuotSMulTop_f_surjective r n
    ((K.moduleCatQuotSMulTop r).iCycles n z)
  refine ⟨w, hw, moduleCatToQuotSMulTop_f_apply_eq_zero_iff.1 ?_⟩
  rw [← moduleCatQuotSMulTop_d_moduleCatToQuotSMulTop_f_apply, hw, moduleCat_d_iCycles_apply]

/-- If the cycle `z` of `K / r K` is the reduction of `w`, then the homology class of `z` vanishes
iff `w` is congruent to a boundary modulo `r`: `r • b = w - d a` for some `a` and `b`. -/
lemma homologyπ_moduleCatQuotSMulTop_eq_zero_iff {m n : ι} (hm : c.prev n = m) {w : K.X n}
    {z : (K.moduleCatQuotSMulTop r).cycles n}
    (hw : (K.moduleCatToQuotSMulTop r).f n w = (K.moduleCatQuotSMulTop r).iCycles n z) :
    (K.moduleCatQuotSMulTop r).homologyπ n z = 0 ↔
      ∃ (a : K.X m) (b : K.X n), r • b = w - K.d m n a := by
  rw [moduleCat_homologyπ_eq_zero_iff_exists_d_eq _ hm,
    (K.moduleCatToQuotSMulTop_f_surjective r m).exists]
  refine exists_congr fun a ↦ ?_
  rw [moduleCatQuotSMulTop_d_moduleCatToQuotSMulTop_f_apply, ← hw, eq_comm,
    moduleCatToQuotSMulTop_f_apply_eq_iff]

section Desc

variable {L : HomologicalComplex (ModuleCat.{v} R) c} (g : K ⟶ L)
  (hg : ∀ i (x : K.X i), g.f i (r • x) = 0)

include hg in
open Pointwise in
/-- A chain map killing `r K` kills the submodule `r K.X i` termwise. -/
private lemma smul_top_le_ker (i : ι) :
    r • (⊤ : Submodule R (K.X i)) ≤ LinearMap.ker (g.f i).hom := fun x hx ↦ by
  obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
  exact hg i y

/-- The chain map `K / r K ⟶ L` induced by a chain map `g : K ⟶ L` that kills `r K`. -/
noncomputable def moduleCatQuotSMulTopDesc : K.moduleCatQuotSMulTop r ⟶ L where
  f i := ModuleCat.ofHom (Submodule.liftQ _ (g.f i).hom (smul_top_le_ker g hg i))
  comm' i j _ := by
    ext y
    obtain ⟨x, rfl⟩ := K.moduleCatToQuotSMulTop_f_surjective r i y
    exact ConcreteCategory.congr_hom (g.comm i j) x

@[simp]
lemma moduleCatQuotSMulTopDesc_f_apply {i : ι} (x : K.X i) :
    (moduleCatQuotSMulTopDesc g hg).f i ((K.moduleCatToQuotSMulTop r).f i x) = g.f i x :=
  Submodule.liftQ_apply (h := smul_top_le_ker g hg i) _ _ x

@[reassoc (attr := simp)]
lemma moduleCatToQuotSMulTop_comp_moduleCatQuotSMulTopDesc :
    K.moduleCatToQuotSMulTop r ≫ moduleCatQuotSMulTopDesc g hg = g := by
  ext i x
  exact moduleCatQuotSMulTopDesc_f_apply g hg x

end Desc

section Map

variable {L M : HomologicalComplex (ModuleCat.{v} R) c}

variable (r) in
/-- The chain map `K / r K ⟶ L / r L` induced by a chain map `φ : K ⟶ L`. -/
noncomputable def moduleCatQuotSMulTopMap (φ : K ⟶ L) :
    K.moduleCatQuotSMulTop r ⟶ L.moduleCatQuotSMulTop r :=
  moduleCatQuotSMulTopDesc (φ ≫ L.moduleCatToQuotSMulTop r) fun i x ↦ by simp

@[simp]
lemma moduleCatQuotSMulTopMap_f_apply (φ : K ⟶ L) {i : ι} (x : K.X i) :
    (moduleCatQuotSMulTopMap r φ).f i ((K.moduleCatToQuotSMulTop r).f i x) =
      (L.moduleCatToQuotSMulTop r).f i (φ.f i x) :=
  moduleCatQuotSMulTopDesc_f_apply _ _ x

@[reassoc (attr := simp)]
lemma moduleCatToQuotSMulTop_comp_moduleCatQuotSMulTopMap (φ : K ⟶ L) :
    K.moduleCatToQuotSMulTop r ≫ moduleCatQuotSMulTopMap r φ =
      φ ≫ L.moduleCatToQuotSMulTop r :=
  moduleCatToQuotSMulTop_comp_moduleCatQuotSMulTopDesc _ _

variable (K r) in
@[simp]
lemma moduleCatQuotSMulTopMap_id : moduleCatQuotSMulTopMap r (𝟙 K) = 𝟙 _ :=
  moduleCatQuotSMulTop_hom_ext (by simp)

@[simp, reassoc]
lemma moduleCatQuotSMulTopMap_comp (φ : K ⟶ L) (ψ : L ⟶ M) :
    moduleCatQuotSMulTopMap r (φ ≫ ψ) =
      moduleCatQuotSMulTopMap r φ ≫ moduleCatQuotSMulTopMap r ψ :=
  moduleCatQuotSMulTop_hom_ext (by simp)

end Map

section ShortExact

variable (K) {r₁ r₂ s : R} (h : r₁ * r₂ = s)

/-- Multiplication by `r₂`, as a chain map `K / r₁ K ⟶ K / s K` for `s = r₁ r₂`. -/
noncomputable def moduleCatQuotSMulTopSMul : K.moduleCatQuotSMulTop r₁ ⟶ K.moduleCatQuotSMulTop s :=
  moduleCatQuotSMulTopDesc (r₂ • K.moduleCatToQuotSMulTop s) fun i x ↦ by
    simp [smul_smul, h]

@[simp]
lemma moduleCatQuotSMulTopSMul_f_apply {i : ι} (x : K.X i) :
    (K.moduleCatQuotSMulTopSMul h).f i ((K.moduleCatToQuotSMulTop r₁).f i x) =
      (K.moduleCatToQuotSMulTop s).f i (r₂ • x) := by
  simp [moduleCatQuotSMulTopSMul]

@[reassoc (attr := simp)]
lemma moduleCatToQuotSMulTop_comp_moduleCatQuotSMulTopSMul :
    K.moduleCatToQuotSMulTop r₁ ≫ K.moduleCatQuotSMulTopSMul h =
      r₂ • K.moduleCatToQuotSMulTop s :=
  moduleCatToQuotSMulTop_comp_moduleCatQuotSMulTopDesc _ _

/-- The projection `K / s K ⟶ K / r₂ K` for `s = r₁ r₂`. -/
noncomputable def moduleCatQuotSMulTopProj :
    K.moduleCatQuotSMulTop s ⟶ K.moduleCatQuotSMulTop r₂ :=
  moduleCatQuotSMulTopDesc (K.moduleCatToQuotSMulTop r₂) fun i x ↦ by
    rw [← h, mul_comm, mul_smul, map_smul, smul_moduleCatToQuotSMulTop_f_apply]

@[simp]
lemma moduleCatQuotSMulTopProj_f_apply {i : ι} (x : K.X i) :
    (K.moduleCatQuotSMulTopProj h).f i ((K.moduleCatToQuotSMulTop s).f i x) =
      (K.moduleCatToQuotSMulTop r₂).f i x :=
  moduleCatQuotSMulTopDesc_f_apply _ _ x

@[reassoc (attr := simp)]
lemma moduleCatToQuotSMulTop_comp_moduleCatQuotSMulTopProj :
    K.moduleCatToQuotSMulTop s ≫ K.moduleCatQuotSMulTopProj h = K.moduleCatToQuotSMulTop r₂ :=
  moduleCatToQuotSMulTop_comp_moduleCatQuotSMulTopDesc _ _

/-- The sequence `K / r₁ K ⟶ K / s K ⟶ K / r₂ K`, for `s = r₁ r₂`, whose maps are multiplication
by `r₂` and the projection. -/
-- `@[expose]` is mandated by the module system: the exported `simps` lemmas and the components of
-- `moduleCatQuotSMulTopShortComplexMap` need the objects of this short complex to unfold.
@[expose, simps]
noncomputable def moduleCatQuotSMulTopShortComplex :
    ShortComplex (HomologicalComplex (ModuleCat.{v} R) c) :=
  ShortComplex.mk (K.moduleCatQuotSMulTopSMul h) (K.moduleCatQuotSMulTopProj h) <|
    moduleCatQuotSMulTop_hom_ext <| by
      ext i x
      simp

/-- If the terms of `K` have no `r₂`-torsion, the sequence
`0 ⟶ K / r₁ K ⟶ K / r₁ r₂ K ⟶ K / r₂ K ⟶ 0` is short exact. -/
lemma moduleCatQuotSMulTopShortComplex_shortExact (hK : ∀ i, IsSMulRegular (K.X i) r₂) :
    (K.moduleCatQuotSMulTopShortComplex h).ShortExact := by
  refine shortExact_of_degreewise_shortExact _ fun i ↦ ?_
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := K.moduleCatToQuotSMulTop_f_surjective s i y
    obtain ⟨z, hz⟩ := moduleCatToQuotSMulTop_f_apply_eq_zero_iff.1 hy
    exact ⟨(K.moduleCatToQuotSMulTop r₁).f i z,
      (K.moduleCatQuotSMulTopSMul_f_apply h z).trans (by rw [hz])⟩
  · rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨x, rfl⟩ := K.moduleCatToQuotSMulTop_f_surjective r₁ i y
    obtain ⟨z, hz⟩ := moduleCatToQuotSMulTop_f_apply_eq_zero_iff.1 hy
    rw [← h, mul_comm, mul_smul] at hz
    exact moduleCatToQuotSMulTop_f_apply_eq_zero_iff.2 ⟨z, hK i hz⟩
  · rw [ModuleCat.epi_iff_surjective]
    intro y
    obtain ⟨x, rfl⟩ := K.moduleCatToQuotSMulTop_f_surjective r₂ i y
    exact ⟨(K.moduleCatToQuotSMulTop s).f i x, K.moduleCatQuotSMulTopProj_f_apply h x⟩

variable {K} {L : HomologicalComplex (ModuleCat.{v} R) c}

/-- The morphism of short exact sequences induced by a chain map `φ : K ⟶ L`. -/
-- `@[expose]` is mandated by the module system for the exported `simps` lemmas on its components.
@[expose, simps]
noncomputable def moduleCatQuotSMulTopShortComplexMap (φ : K ⟶ L) :
    K.moduleCatQuotSMulTopShortComplex h ⟶ L.moduleCatQuotSMulTopShortComplex h where
  τ₁ := moduleCatQuotSMulTopMap r₁ φ
  τ₂ := moduleCatQuotSMulTopMap s φ
  τ₃ := moduleCatQuotSMulTopMap r₂ φ
  comm₁₂ := moduleCatQuotSMulTop_hom_ext <| by simp [moduleCatQuotSMulTopShortComplex]
  comm₂₃ := moduleCatQuotSMulTop_hom_ext <| by simp [moduleCatQuotSMulTopShortComplex]

end ShortExact

section ExtendScalars

variable (K : HomologicalComplex (ModuleCat.{max v u} R) c) {r : R}

/-- For `r ∈ J`, multiplication by `r` on `K` followed by the unit of the degreewise extension and
restriction of scalars along `R → R ⧸ J` is zero. -/
@[reassoc]
theorem smul_id_comp_extendRestrictScalarsAdj_mk_unit_app {J : Ideal R} (hr : r ∈ J) :
    (r • 𝟙 K) ≫ ((ModuleCat.extendRestrictScalarsAdj
      (Ideal.Quotient.mk J)).mapHomologicalComplex c).unit.app K = 0 := by
  ext i : 1
  rw [comp_f, smul_f_apply, id_f, Adjunction.mapHomologicalComplex_unit_app_f]
  exact Ideal.smul_id_comp_extendRestrictScalarsAdj_mk_unit_app (K.X i) hr

variable {K} in
/-- **Reduction of a complex modulo a regular element.** If `r` acts injectively on the terms of
`K`, multiplication by `r` and the unit of the degreewise extension and restriction of scalars along
`R → R ⧸ (r)` form a short exact sequence `0 ⟶ K ⟶ K ⟶ K/rK ⟶ 0`. -/
theorem shortExact_smul_id_extendRestrictScalarsAdj_mk_unit_app
    (hK : ∀ i, IsSMulRegular (K.X i) r) :
    (ShortComplex.mk (r • 𝟙 K) _ (K.smul_id_comp_extendRestrictScalarsAdj_mk_unit_app
      (Ideal.mem_span_singleton_self r))).ShortExact :=
  have hr := Ideal.mem_span_singleton_self r
  shortExact_of_degreewise_shortExact _ fun i ↦
    (ShortComplex.shortExact_iff_of_iso
      (ShortComplex.isoMk
        (S₁ := (ShortComplex.mk (r • 𝟙 K) _
          (K.smul_id_comp_extendRestrictScalarsAdj_mk_unit_app hr)).map (eval _ _ i))
        (S₂ := .mk (r • 𝟙 (K.X i)) _
          (Ideal.smul_id_comp_extendRestrictScalarsAdj_mk_unit_app (K.X i) hr))
        (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp))).2
      (Ideal.shortExact_smul_id_extendRestrictScalarsAdj_mk_unit_app (hK i))

end ExtendScalars

end HomologicalComplex
