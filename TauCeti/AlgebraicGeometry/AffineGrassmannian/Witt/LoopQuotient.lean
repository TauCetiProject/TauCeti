/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Perfect
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Translate
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Dimension.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.FieldIntersection
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Cartan
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Dimension.Affine
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Dimension.Fiber
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.RingTheory.AffineGrassmannian.Lattice.RelativePosition
import TauCeti.RingTheory.WittVector.Truncated.Basic
import TauCeti.RingTheory.WittVector.FractionRing
import TauCeti.RingTheory.WittVector.MapEquiv
import TauCeti.RingTheory.WittVector.Pullback

/-!
# Quotients of a space of Witt vectors by lattices, and their dimension

Let `k` be a perfect field of characteristic `p`. For a perfect `k`-algebra `S` let
`𝕃 S = W(S)[1/p]`. A lattice `Λ` in `(𝕃 k)^ι` has a base change `Λ_S` in `(𝕃 S)^ι`, and the
quotients `(𝕃 S)^ι ⧸ Λ_S` form a functor in `S`. It is a union of perfections of affine spaces. This
functor is the loop space `S ↦ (𝕃 S)^ι` modulo an open subgroup: a subset of the loop space which is
stable under `Λ` is the preimage of a subfunctor of the quotient, and its dimension relative to `Λ`
is the dimension of this subfunctor.

The choice of `Λ` only matters up to a shift. Let `Λ' ≤ Λ`, and let `Y` be a subfunctor of
`S ↦ (𝕃 S)^ι ⧸ Λ_S` whose inclusion is a fieldwise embedding: whether a point over a perfect field
lies in `Y` can be tested over any perfect extension field. Then the preimage of `Y` under
`(𝕃 S)^ι ⧸ Λ'_S → (𝕃 S)^ι ⧸ Λ_S` has dimension `dim Y + length (Λ ⧸ Λ')`. In coordinates
`Λ = g W^ι` and `Λ' = g diag(p ^ μ) W^ι`, and the fibres are parametrised, bijectively on points
over perfect fields, by the affine space of the Witt coefficients of index `m < μ i` in the
coordinate `i`.

## Main definitions

* `TauCeti.AffineGrassmannian.wittLoopQuotientFunctor Λ`: the functor `S ↦ (𝕃 S)^ι ⧸ Λ_S`.
* `TauCeti.AffineGrassmannian.wittLoopQuotientMap`: the projection from the quotient by `Λ'` to
  that by `Λ`, for `Λ' ≤ Λ`.

## Main results

* `TauCeti.AffineGrassmannian.wittLoopQuotientFunctor_mk_eq_mk_iff`,
  `TauCeti.AffineGrassmannian.wittLoopQuotientFunctor_GL_smul_standard_mk_eq_mk_iff`: when two
  vectors have the same class, for an arbitrary lattice and for `g W(k)^ι`.
* `TauCeti.AffineGrassmannian.preservesFieldIntersections_wittLoopQuotientFunctor`: a vector
  modulo `Λ` which is defined over two perfect fields is defined over their intersection.
* `TauCeti.AffineGrassmannian.wittLoopQuotientMap_app_surjective`: the projections are surjective.
* `TauCeti.AffineGrassmannian.wittLoopQuotientMap_refl`,
  `TauCeti.AffineGrassmannian.wittLoopQuotientMap_comp`: functoriality of the projections.
* `TauCeti.AffineGrassmannian.algebraMap_comp_sub_mem_diagonal_iff`: for natural exponents `a`, two
  vectors over `W(S)` are congruent modulo `diag(p ^ a) W(S)^ι` exactly when the truncations of
  their `i`-th coordinates at `a i` agree.
* `TauCeti.AffineGrassmannian.dimension_preimage_wittLoopQuotientMap`: the dimension of the
  preimage under the projection of a subfunctor whose inclusion is a fieldwise embedding.

## References

* U. Görtz, T. Haines, R. Kottwitz, D. Reuman, *Dimensions of some affine Deligne–Lusztig
  varieties*, Ann. Sci. École Norm. Sup. 39 (2006), §5.3.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math. 185
  (2017), §3.1.
-/

public section

open CategoryTheory CommAlgCat Matrix TauCeti.CommAlgCat TauCeti.FunctorOfPoints.Perfect

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe w v u

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p
local notation "𝕃" R:max => Localization.Away (p : WittVector p R)

/-! ### The functor -/

section Functor

variable {ι : Type v} [Finite ι] {k : Type u} [CommRing k]

/-- The functor `S ↦ (𝕃 S)^ι ⧸ Λ_S` on perfect `k`-algebras, where `𝕃 S = W(S)[1/p]` and `Λ_S` is
the base change of the lattice `Λ` along `W(k) → W(S)`. -/
noncomputable abbrev wittLoopQuotientFunctor (Λ : ProjectiveLattice (𝕎 k) (𝕃 k) (ι → 𝕃 k)) :
    PerfectFpAlgCat.{w} p k ⥤ Type (max v w) where
  obj S := (ι → 𝕃 S.obj) ⧸
    (Λ.awayNatCastBaseChange (WittVector.map (algebraMap k S.obj))).toSubmodule
  map {S T} f := ↾Submodule.mapQ _ _ ((Localization.awayNatCastSemilinearMap p
      (WittVector.map (f.hom.hom : S.obj →+* T.obj))).compLeftSemilinear ι) (fun v hv ↦ by
    rw [Submodule.mem_comap, Localization.coe_compLeftSemilinear_awayNatCastSemilinearMap,
      ← awayNatCastBaseChange_map_algebraMap f.hom.hom]
    exact compLeft_mem_awayNatCastBaseChange _ hv)
  -- In `map_id` and `map_comp`, the ring maps underlying `𝟙 S` and `f ≫ g` are, by definition, the
  -- identity and the composite of the underlying ring maps.
  map_id S := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp only [ConcreteCategory.id_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk,
      Submodule.mapQ_apply]
    rw [Localization.coe_compLeftSemilinear_awayNatCastSemilinearMap]
    have h : WittVector.map (p := p) ((𝟙 S : S ⟶ S).hom.hom : S.obj →+* S.obj) = RingHom.id _ :=
      WittVector.map_id _
    rw [h, Localization.coe_compLeft_awayNatCastMap_id, id]
  map_comp {S T U} f g := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp only [ConcreteCategory.comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk,
      Submodule.mapQ_apply]
    simp only [Localization.coe_compLeftSemilinear_awayNatCastSemilinearMap]
    have h : WittVector.map (p := p) ((f ≫ g).hom.hom : S.obj →+* U.obj) =
        (WittVector.map (g.hom.hom : T.obj →+* U.obj)).comp
          (WittVector.map (f.hom.hom : S.obj →+* T.obj)) :=
      WittVector.map_comp _ _
    rw [h, Localization.compLeft_awayNatCastMap_comp_apply]

variable {Λ Λ' : ProjectiveLattice (WittVector p k) (Localization.Away (p : WittVector p k))
  (ι → Localization.Away (p : WittVector p k))} {S T : PerfectFpAlgCat.{w} p k}

-- This is a `simp↓` lemma because `simp` would otherwise unfold the functor first.
/-- A map of algebras acts on the class of a vector through the coordinates of the vector. -/
@[simp↓]
theorem wittLoopQuotientFunctor_map_mk (f : S ⟶ T) (x : ι → 𝕃 S.obj) :
    (wittLoopQuotientFunctor Λ).map f (Submodule.Quotient.mk x) = Submodule.Quotient.mk
      ((Localization.awayNatCastMap p (WittVector.map (f.hom.hom : S.obj →+* T.obj))).compLeft ι
        x) := by
  simp only [TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, Submodule.mapQ_apply,
    Localization.coe_compLeftSemilinear_awayNatCastSemilinearMap]

/-- Two vectors have the same class in `(𝕃 S)^ι ⧸ Λ_S` exactly when their difference lies in
`Λ_S`. -/
theorem wittLoopQuotientFunctor_mk_eq_mk_iff (x y : ι → 𝕃 S.obj) :
    (Submodule.Quotient.mk x : (wittLoopQuotientFunctor Λ).obj S) = Submodule.Quotient.mk y ↔
      x - y ∈ Λ.awayNatCastBaseChange (WittVector.map (algebraMap k S.obj)) := by
  rw [Submodule.Quotient.eq, mem_toSubmodule]

/-- For the lattice `Λ = g W(k)^ι`, two vectors `x` and `y` have the same class in
`(𝕃 S)^ι ⧸ Λ_S` exactly when `g⁻¹ x` and `g⁻¹ y` differ by an integral vector. -/
theorem wittLoopQuotientFunctor_GL_smul_standard_mk_eq_mk_iff {ι : Type v} [Fintype ι]
    [DecidableEq ι] [FaithfulSMul (𝕎 k) (𝕃 k)] (g : GL ι (𝕃 k)) (x y : ι → 𝕃 S.obj) :
    (Submodule.Quotient.mk x : (wittLoopQuotientFunctor (g • standard (𝕎 k) (𝕃 k) ι)).obj S) =
        Submodule.Quotient.mk y ↔
      ∀ i, ((wittMapGL S.obj g⁻¹).val *ᵥ x) i - ((wittMapGL S.obj g⁻¹).val *ᵥ y) i ∈
        Set.range (algebraMap (𝕎 S.obj) (𝕃 S.obj)) := by
  rw [wittLoopQuotientFunctor_mk_eq_mk_iff, awayNatCastBaseChange_GL_smul_standard, mem_GL_smul,
    ← map_inv, mulVec_sub, mem_standard]
  simp only [Pi.sub_apply]

/-- For `Λ' ≤ Λ`, the projection `(𝕃 S)^ι ⧸ Λ'_S → (𝕃 S)^ι ⧸ Λ_S`. -/
noncomputable def wittLoopQuotientMap (h : Λ' ≤ Λ) :
    wittLoopQuotientFunctor.{w} Λ' ⟶ wittLoopQuotientFunctor Λ where
  app S := ↾Submodule.factor (toSubmodule_le_toSubmodule.2
    (awayNatCastBaseChange_mono (WittVector.map (algebraMap k S.obj)) h))
  naturality S T f := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, wittLoopQuotientFunctor_map_mk]
    -- both sides are the class of the image of `x`, as `Submodule.factor` preserves representatives
    exact (wittLoopQuotientFunctor_map_mk f x).symm

/-- The projection sends the class of `x` to the class of `x`. -/
@[simp]
theorem wittLoopQuotientMap_app_mk (h : Λ' ≤ Λ) (x : ι → 𝕃 S.obj) :
    (wittLoopQuotientMap h).app S (Submodule.Quotient.mk x) = Submodule.Quotient.mk x :=
  (rfl)

/-- The projection is surjective on points. -/
theorem wittLoopQuotientMap_app_surjective (h : Λ' ≤ Λ) (S : PerfectFpAlgCat.{w} p k) :
    Function.Surjective ((wittLoopQuotientMap h).app S) := fun x ↦ by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨Submodule.Quotient.mk x, wittLoopQuotientMap_app_mk h x⟩

/-- The projection for `Λ ≤ Λ` is the identity. -/
@[simp]
theorem wittLoopQuotientMap_refl (Λ : ProjectiveLattice (𝕎 k) (𝕃 k) (ι → 𝕃 k)) :
    wittLoopQuotientMap.{w} (le_refl Λ) = 𝟙 _ := by
  refine NatTrans.ext (funext fun S ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [wittLoopQuotientMap_app_mk, NatTrans.id_app, ConcreteCategory.id_apply]

/-- The projections for `Λ'' ≤ Λ' ≤ Λ` compose to the projection for `Λ'' ≤ Λ`. -/
@[reassoc (attr := simp)]
theorem wittLoopQuotientMap_comp {Λ'' : ProjectiveLattice (𝕎 k) (𝕃 k) (ι → 𝕃 k)}
    (h' : Λ'' ≤ Λ') (h : Λ' ≤ Λ) :
    wittLoopQuotientMap.{w} h' ≫ wittLoopQuotientMap h =
      wittLoopQuotientMap (h'.trans h) := by
  refine NatTrans.ext (funext fun S ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, wittLoopQuotientMap_app_mk,
    wittLoopQuotientMap_app_mk, wittLoopQuotientMap_app_mk]

end Functor

/-! ### Intersections of fields -/

section Field

variable {ι : Type v} {k : Type u} [Field k]

/-- A class modulo the base change of `g W(k)^ι` is the image of the class of `g z` exactly when
`z`, over the larger algebra, differs from `g⁻¹ x` by an integral vector. -/
private theorem map_mk_mulVec_eq_mk_iff [Fintype ι] [DecidableEq ι] (g : GL ι (𝕃 k))
    {S T : PerfectFpAlgCat.{w} p k} (f : S ⟶ T) (z : ι → 𝕃 S.obj) (x : ι → 𝕃 T.obj) :
    (wittLoopQuotientFunctor (g • standard (𝕎 k) (𝕃 k) ι)).map f
        (Submodule.Quotient.mk ((wittMapGL S.obj g).val *ᵥ z)) = Submodule.Quotient.mk x ↔
      ∀ i, Localization.awayNatCastMap p (WittVector.map (f.hom.hom : S.obj →+* T.obj)) (z i) -
        ((wittMapGL T.obj g⁻¹).val *ᵥ x) i ∈ Set.range (algebraMap (𝕎 T.obj) (𝕃 T.obj)) := by
  rw [wittLoopQuotientFunctor_map_mk, wittLoopQuotientFunctor_GL_smul_standard_mk_eq_mk_iff,
    compLeft_wittMapGL_mulVec, map_inv, GeneralLinearGroup.inv_mulVec_mulVec]
  simp only [RingHom.compLeft_apply, Function.comp_apply]

/-- **Vectors modulo a lattice preserve intersections of fields.** Let `Λ` be a lattice in
`(𝕃 k)^ι` for a field `k`. If a class in `(𝕃 K)^ι ⧸ Λ_K` and one in `(𝕃 L)^ι ⧸ Λ_L`, for perfect
fields `K` and `L`, agree over a perfect field containing both, then they come from a class over the
intersection of `K` and `L`. -/
theorem preservesFieldIntersections_wittLoopQuotientFunctor
    [Finite ι] (Λ : ProjectiveLattice (𝕎 k) (𝕃 k) (ι → 𝕃 k)) :
    PreservesFieldIntersections (wittLoopQuotientFunctor.{w} Λ) where
  exists_map_eq {K L M} hK hL hM φ ψ x y h := by
    classical
    have := Fintype.ofFinite ι
    have := hM.nontrivial
    have : CharP M.obj p := M.property.charP_of_nontrivial
    have : CharP k p := (algebraMap k M.obj).charP (algebraMap k M.obj).injective p
    obtain ⟨g, rfl⟩ := exists_GL_smul_standard_eq (.powers (p : 𝕎 k)) Λ
    obtain ⟨K₀, hK₀, α, β, hαβ, hmem⟩ := PerfectFpAlgCat.exists_isField_isPullback hK hL φ ψ
    obtain ⟨K₀, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hK₀
    obtain ⟨K, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hK
    obtain ⟨L, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hL
    obtain ⟨M, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hM
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [wittLoopQuotientFunctor_map_mk, wittLoopQuotientFunctor_map_mk,
      wittLoopQuotientFunctor_GL_smul_standard_mk_eq_mk_iff,
      ← compLeft_wittMapGL_mulVec φ.hom.hom, ← compLeft_wittMapGL_mulVec ψ.hom.hom] at h
    choose z hz hz' using fun i ↦ TauCeti.WittVector.exists_awayNatCastMap_sub_mem_range
      (α := α.hom.hom.toRingHom) (β := β.hom.hom.toRingHom) (fun a b ↦ (hmem a b).1) (h i)
    refine ⟨_, hK₀, α, β, Submodule.Quotient.mk ((wittMapGL K₀ g).val *ᵥ z), hαβ.w, ?_, ?_⟩
    · exact (map_mk_mulVec_eq_mk_iff g α z x).2 hz
    · exact (map_mk_mulVec_eq_mk_iff g β z y).2 hz'

end Field

/-! ### The fibres of the projections -/

section Fiber

variable {ι : Type v} {k : Type u} [Field k]

open scoped _root_.WittVector in
/-- Let `S` be a perfect ring of characteristic `p`. Two vectors over `W(S)` are congruent modulo
the lattice `diag(p ^ a) W(S)^ι`, for natural exponents `a`, exactly when the truncations of their
`i`-th coordinates at `a i` agree. -/
theorem algebraMap_comp_sub_mem_diagonal_iff {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
    [Fintype ι] [DecidableEq ι] (a : ι → ℕ)
    (hS : IsUnit (algebraMap (𝕎 S) (𝕃 S) p)) (x y : ι → 𝕎 S) :
    algebraMap (𝕎 S) (𝕃 S) ∘ x -
        algebraMap (𝕎 S) (𝕃 S) ∘ y ∈ diagonal (fun i ↦ (a i : ℤ)) hS ↔
      ∀ i, WittVector.truncate (a i) (x i) = WittVector.truncate (a i) (y i) := by
  have h : algebraMap (𝕎 S) (𝕃 S) ∘ x -
      algebraMap (𝕎 S) (𝕃 S) ∘ y =
        (standardEquiv (𝕎 S) (𝕃 S) ι (x - y) : ι → _) := by
    ext
    simp
  rw [h, coe_standardEquiv_mem_diagonal_natCast_iff]
  exact forall_congr' fun i ↦ by
    rw [← RingHom.sub_mem_ker_iff, WittVector.ker_truncate, Ideal.mem_span_singleton, Pi.sub_apply]

/-- The vector of Witt vectors whose `i`-th coordinate has the coefficients `t ⟨i, m⟩` for
`m < μ i`, and `0` afterwards. -/
private noncomputable def fiberVector {S : Type*} [CommRing S] {μ : ι → ℕ}
    (t : (Σ i, Fin (μ i)) → S) : ι → 𝕎 S :=
  fun i ↦ (TruncatedWittVector.mk p fun m ↦ t ⟨i, m⟩).out

/-- The vector `fiberVector t` is natural in the algebra. -/
private theorem map_fiberVector {S T : Type*} [CommRing S] [CommRing T] {μ : ι → ℕ} (f : S →+* T)
    (t : (Σ i, Fin (μ i)) → S) :
    WittVector.map f ∘ fiberVector (p := p) t = fiberVector (f ∘ t) := by
  funext i
  simp only [fiberVector, Function.comp_apply, ← TruncatedWittVector.out_map]
  congr 1
  ext m
  simp

/-- The coefficients of index less than `μ i` of `a i` determine `t`. -/
private theorem truncate_fiberVector_eq_iff {S : Type*} [CommRing S] {μ : ι → ℕ}
    (t : (Σ i, Fin (μ i)) → S) (a : ι → 𝕎 S) :
    (∀ i, WittVector.truncate (μ i) (fiberVector (p := p) t i) = WittVector.truncate (μ i) (a i)) ↔
      t = fun i ↦ (a i.1).coeff i.2 := by
  simp [fiberVector, TruncatedWittVector.ext_iff, funext_iff, Sigma.forall]

/-- The vector `x + g v` over `T`, where `v` is the integral vector with coefficients `t`. -/
private noncomputable def fiberPoint [Fintype ι] [DecidableEq ι] {K T : Type*} [CommRing K]
    [CommRing T] [Algebra k T] (g : GL ι (𝕃 k)) {μ : ι → ℕ} (f : K →+* T) (x : ι → 𝕃 K)
    (t : (Σ i, Fin (μ i)) → T) : ι → 𝕃 T :=
  (Localization.awayNatCastMap p (WittVector.map f)).compLeft ι x +
    (wittMapGL T g).val *ᵥ (algebraMap (𝕎 T) (𝕃 T) ∘ fiberVector t)

/-- The vector `fiberPoint g f x t` is natural in the algebra. -/
private theorem compLeft_fiberPoint [Fintype ι] [DecidableEq ι] {K T T' : Type*} [CommRing K]
    [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T'] (g : GL ι (𝕃 k)) {μ : ι → ℕ}
    (f : K →+* T) (φ : T →ₐ[k] T') (x : ι → 𝕃 K) (t : (Σ i, Fin (μ i)) → T) :
    (Localization.awayNatCastMap p (WittVector.map (φ : T →+* T'))).compLeft ι
        (fiberPoint g f x t) = fiberPoint g ((φ : T →+* T').comp f) x (φ ∘ t) := by
  rw [fiberPoint, map_add, compLeft_wittMapGL_mulVec, fiberPoint]
  congr 2
  · ext i
    simp [WittVector.map_comp, Localization.awayNatCastMap_comp]
  · have h := map_fiberVector (p := p) (φ : T →+* T') t
    rw [AlgHom.coe_toRingHom] at h
    rw [← h]
    ext i
    simp

/-- The vector `x + g v` is congruent to `x` modulo `g W^ι`. -/
private theorem fiberPoint_sub_mem [Fintype ι] [DecidableEq ι] {K T : Type*} [CommRing K]
    [CommRing T] [Algebra k T] [FaithfulSMul (𝕎 T) (𝕃 T)] (g : GL ι (𝕃 k)) {μ : ι → ℕ}
    (f : K →+* T) (x : ι → 𝕃 K) (t : (Σ i, Fin (μ i)) → T) :
    fiberPoint g f x t - (Localization.awayNatCastMap p (WittVector.map f)).compLeft ι x ∈
      wittMapGL T g • standard (𝕎 T) (𝕃 T) ι := by
  rw [fiberPoint, add_sub_cancel_left, mem_GL_smul, GeneralLinearGroup.inv_mulVec_mulVec,
    mem_standard]
  exact fun i ↦ ⟨_, rfl⟩

open scoped _root_.WittVector in
/-- Every vector congruent to `x` modulo `g W^ι` is congruent modulo `g diag(p ^ μ) W^ι` to
`x + g v` for exactly one family of coefficients. -/
private theorem existsUnique_sub_fiberPoint_mem [Fintype ι] [DecidableEq ι] {K T : Type*}
    [CommRing K] [CommRing T] [Algebra k T] [CharP T p] [PerfectRing T p] (g : GL ι (𝕃 k))
    (μ : ι → ℕ) (f : K →+* T) (x : ι → 𝕃 K)
    (hp : IsUnit (algebraMap (𝕎 T) (𝕃 T) p)) {y : ι → 𝕃 T}
    (hy : y - (Localization.awayNatCastMap p (WittVector.map f)).compLeft ι x ∈
      wittMapGL T g • standard (𝕎 T) (𝕃 T) ι) :
    ∃! t : (Σ i, Fin (μ i)) → T,
      fiberPoint g f x t - y ∈ wittMapGL T g • diagonal (fun i ↦ (μ i : ℤ)) hp := by
  rw [mem_GL_smul, mem_standard] at hy
  choose a ha using hy
  have hsub (t : (Σ i, Fin (μ i)) → T) : ((wittMapGL T g)⁻¹).val *ᵥ (fiberPoint g f x t - y) =
      algebraMap (𝕎 T) (𝕃 T) ∘ fiberVector t - algebraMap (𝕎 T) (𝕃 T) ∘ a := by
    rw [show algebraMap (𝕎 T) (𝕃 T) ∘ a = _ from funext ha, eq_sub_iff_add_eq, ← mulVec_add,
      fiberPoint, sub_add_sub_cancel, add_sub_cancel_left, GeneralLinearGroup.inv_mulVec_mulVec]
  have h (t : (Σ i, Fin (μ i)) → T) :
      fiberPoint g f x t - y ∈ wittMapGL T g • diagonal (fun i ↦ (μ i : ℤ)) hp ↔
        t = fun i ↦ (a i.1).coeff i.2 := by
    rw [← truncate_fiberVector_eq_iff (p := p), ← algebraMap_comp_sub_mem_diagonal_iff μ hp,
      mem_GL_smul, hsub]
  simp only [h, existsUnique_eq]

/-- The map from affine space over `S` to the quotient by `Λ'` which sends a family `t` of
coefficients to the class of `x + g v`. -/
private noncomputable def fiberMap [Fintype ι] [DecidableEq ι]
    (Λ' : ProjectiveLattice (𝕎 k) (𝕃 k) (ι → 𝕃 k)) (g : GL ι (𝕃 k)) (μ : ι → ℕ)
    {S : PerfectFpAlgCat.{w} p k} (x : ι → 𝕃 S.obj) :
    PerfectFpAlgCat.affineSpace.{w} p S.obj (Σ i, Fin (μ i)) ⟶
      perfectRestrictScalars (algebraMap k S.obj) ⋙ wittLoopQuotientFunctor.{w} Λ' where
  app T := ↾fun t ↦ Submodule.Quotient.mk <|
    fiberPoint (T := ((perfectRestrictScalars (algebraMap k S.obj)).obj T).obj) g
      (perfectStructureMap T).hom.hom.toRingHom x t
  naturality T T' φ := by
    refine ConcreteCategory.hom_ext _ _ fun t ↦ ?_
    -- The functor on the right is a composite, whose maps `rw` does not unfold; and affine space
    -- sends `φ` to the composition with `φ`. The ring map underlying a composite of maps of
    -- algebras is, by definition, the composite of the underlying ring maps.
    refine Eq.trans ?_ (wittLoopQuotientFunctor_map_mk
      ((perfectRestrictScalars (algebraMap k S.obj)).map φ) _).symm
    refine congrArg Submodule.Quotient.mk (Eq.trans ?_ (compLeft_fiberPoint _ _ _ _ _).symm)
    exact congrArg (fun f ↦ fiberPoint g f x _)
      (congrArg (fun f ↦ f.hom.hom.toRingHom) (perfectStructureMap_comp_map φ).symm)

/-- The value of `fiberMap` at a family of coefficients. -/
private theorem fiberMap_app_apply [Fintype ι] [DecidableEq ι]
    (Λ' : ProjectiveLattice (𝕎 k) (𝕃 k) (ι → 𝕃 k)) (g : GL ι (𝕃 k)) (μ : ι → ℕ)
    {S : PerfectFpAlgCat.{w} p k} (x : ι → 𝕃 S.obj) (T : PerfectFpAlgCat.{w} p S.obj)
    (t : (Σ i, Fin (μ i)) → ((perfectRestrictScalars (algebraMap k S.obj)).obj T).obj) :
    (fiberMap Λ' g μ x).app T t = Submodule.Quotient.mk
      (fiberPoint g (perfectStructureMap T).hom.hom.toRingHom x t) :=
  rfl

/-- On points over perfect fields, `fiberMap` is a bijection of affine space with the fibre over the
class of `x`. -/
private theorem bijOn_fiberMap [Fintype ι] [DecidableEq ι] {g : GL ι (𝕃 k)} {μ : ι → ℕ}
    {hp : IsUnit (algebraMap (𝕎 k) (𝕃 k) p)}
    (h : g • ProjectiveLattice.diagonal (fun i ↦ (μ i : ℤ)) hp ≤ g • standard (𝕎 k) (𝕃 k) ι)
    {S : PerfectFpAlgCat.{w} p k} (x : ι → 𝕃 S.obj) {T : PerfectFpAlgCat.{w} p S.obj}
    (hT : IsField T.obj) :
    Set.BijOn ((fiberMap (g • ProjectiveLattice.diagonal (fun i ↦ (μ i : ℤ)) hp) g μ x).app T)
      Set.univ ((fiber (wittLoopQuotientMap h) (Submodule.Quotient.mk x)).obj T) := by
  let T' := (perfectRestrictScalars (algebraMap k S.obj)).obj T
  let f : S.obj →+* T'.obj := (perfectStructureMap T).hom.hom.toRingHom
  have : Nontrivial T'.obj := hT.nontrivial
  have : CharP T'.obj p := T'.property.charP_of_nontrivial
  have : PerfectRing T'.obj p := T'.property.perfectRing
  have hp' : IsUnit (algebraMap (𝕎 T'.obj) (𝕃 T'.obj) p) := IsLocalization.Away.algebraMap_isUnit _
  have hΛ := awayNatCastBaseChange_GL_smul_diagonal (S := T'.obj) g (fun i ↦ (μ i : ℤ)) hp hp'
  have hfib (y : ι → 𝕃 T'.obj) :
      (Submodule.Quotient.mk y : (wittLoopQuotientFunctor
          (g • ProjectiveLattice.diagonal (fun i ↦ (μ i : ℤ)) hp)).obj T') ∈
          (fiber (wittLoopQuotientMap h) (Submodule.Quotient.mk x)).obj T ↔
        (y : ι → 𝕃 T'.obj) - (Localization.awayNatCastMap p (WittVector.map f)).compLeft ι x ∈
            wittMapGL T'.obj g • standard (𝕎 T'.obj) (𝕃 T'.obj) ι := by
    rw [mem_fiber, wittLoopQuotientFunctor_map_mk]
    refine (wittLoopQuotientFunctor_mk_eq_mk_iff _ _).trans ?_
    rw [awayNatCastBaseChange_GL_smul_standard]
    -- `T'` is `T` with the scalars restricted to `k`, and `f` is its structure map over `S`
    rfl
  refine ⟨fun (t : (Σ i, Fin (μ i)) → T'.obj) _ ↦ ?_, fun (t : (Σ i, Fin (μ i)) → T'.obj) _
      (t' : (Σ i, Fin (μ i)) → T'.obj) _ htt' ↦ ?_, fun y hy ↦ ?_⟩
  · rw [fiberMap_app_apply]
    exact (hfib _).2 (fiberPoint_sub_mem g f x t)
  · rw [fiberMap_app_apply, fiberMap_app_apply] at htt'
    refine (existsUnique_sub_fiberPoint_mem g μ f x hp' (fiberPoint_sub_mem g f x t')).unique
      ?_ (by rw [sub_self]; exact zero_mem _)
    exact hΛ ▸ (wittLoopQuotientFunctor_mk_eq_mk_iff _ _).1 htt'
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨t, ht, -⟩ := existsUnique_sub_fiberPoint_mem g μ f x hp' ((hfib y).1 hy)
    refine ⟨t, trivial, (fiberMap_app_apply _ g μ x T t).trans ?_⟩
    exact (wittLoopQuotientFunctor_mk_eq_mk_iff _ _).2 (by rwa [hΛ])

/-- **Dimensions and a change of lattice.** Let `k` be a perfect field of characteristic `p` and let
`Λ' ≤ Λ` be lattices in `(𝕃 k)^ι`. The preimage of a subfunctor `Y` of `S ↦ (𝕃 S)^ι ⧸ Λ_S` in
`S ↦ (𝕃 S)^ι ⧸ Λ'_S` has dimension `dim Y + length (Λ ⧸ Λ')`, if the inclusion of `Y` is a fieldwise
embedding. -/
theorem dimension_preimage_wittLoopQuotientMap [Finite ι] [CharP k p] [PerfectRing k p]
    {Λ Λ' : ProjectiveLattice (𝕎 k) (𝕃 k) (ι → 𝕃 k)} (h : Λ' ≤ Λ)
    {Y : Subfunctor (wittLoopQuotientFunctor.{w} Λ)} (hY : IsFieldwiseEmbedding Y.ι) :
    dimension (Y.preimage (wittLoopQuotientMap h)).toFunctor =
      dimension Y.toFunctor + (Module.length (𝕎 k) (RelQuotient Λ Λ') : ℕ∞) := by
  classical
  have := Fintype.ofFinite ι
  have hp : Irreducible (p : 𝕎 k) := WittVector.irreducible p
  obtain ⟨a, ha⟩ := exists_hasRelativePosition
    (IsLocalization.Away.algebraMap_isUnit (S := 𝕃 k) (p : 𝕎 k)) Λ Λ' hp
  lift a to ι → ℕ using (ha.ge_iff_nonneg hp.not_isUnit).1 h
  have hlen := ha.length_relQuotient hp
  obtain ⟨g, rfl, rfl⟩ := hasRelativePosition_iff.1 ha
  refine dimension_preimage_eq_dimension_add_of_bijOn
    (preservesFieldIntersections_wittLoopQuotientFunctor _) (fun K _ _ _ hK x ↦ ?_) hY
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine ⟨_, fiberMap (S := ⟨of k K, hK⟩) _ g a x, fun T hT ↦ bijOn_fiberMap h x hT, ?_⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  rw [hlen]
  exact (dimension_affineSpace_of_finite (p := p) (k := K) _).trans (by simp)

end Fiber

end TauCeti.AffineGrassmannian
