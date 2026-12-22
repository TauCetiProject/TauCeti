/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Away.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.RestrictedProduct
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.GeneralLinearGroup
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Finite adelic points supported at one place

Let `R` be a Dedekind domain with fraction field `K` and let `G = Spec H` be an affine group over
`K`. A finite adelic point `x ∈ G(𝔸_{K,f})` has a component `p_v(x) ∈ G(K_v)` at every finite
place `v` (`TauCeti.AdelicPoints.finiteLocalProjection`), and it is determined by these components.
This file constructs the homomorphism in the other direction, the inclusion at `v`,
`ι_v : G(K_v) → G(𝔸_{K,f})`: the point `ι_v(g)` has component `g` at `v` and the identity point as
component at every other place. Its counterpart for the points away from `v` is the identity
extension `e_v : G(𝔸_{K,f}^{v}) → G(𝔸_{K,f})` (`TauCeti.AdelicPoints.finiteAwayInclusion`).

Points supported at different places commute, `ι_v` is a closed embedding onto the points trivial
away from `v`, and `G(𝔸_{K,f})` is the product of `G(K_v)` and the kernel of `p_v`, which is
`G(𝔸_{K,f}^{v})` through `e_v`. These maps move local objects at `v`, such as the double cosets of
a Hecke operator at `v`, into the adelic group.

The components away from `v` are those of the identity point, and not zero: for a coordinate
function `h ∈ H`, the value of `ι_v(g)` at `h` has component `ε(h)` at `w ≠ v`, with `ε` the
counit. For the additive group this is extension by `0`, for the multiplicative group extension
by `1`.

## Main declarations

* `TauCeti.AdelicPoints.finiteLocalInclusion`: the homomorphism `ι_v`.
* `TauCeti.AdelicPoints.commute_finiteLocalInclusion`: `ι_v(g)` commutes with every point whose
  component at `v` is trivial.
* `TauCeti.AdelicPoints.finiteLocalProjection_noncommProd_finiteLocalInclusion`: the components of
  a product of points supported at different places.
* `TauCeti.AdelicPoints.isClosedEmbedding_finiteLocalInclusion`,
  `TauCeti.AdelicPoints.range_finiteLocalInclusion`: `ι_v` is a closed embedding, with image the
  points trivial away from `v`.
* `TauCeti.AdelicPoints.finiteAwayKerContinuousMulEquiv`: `G(𝔸_{K,f}^{v}) ≃ₜ* ker p_v`.
* `TauCeti.AdelicPoints.finiteLocalProdKerContinuousMulEquiv`:
  `G(𝔸_{K,f}) ≃ₜ* G(K_v) × ker p_v`.
* `TauCeti.IntegralModel.SIntegerModel.restrictedProductContinuousMulEquiv_finiteLocalInclusion`:
  in the restricted product of the local points, `ι_v` is `RestrictedProduct.mulSingleMonoidHom`.
* `TauCeti.AdelicPoints.pointsMulEquiv_finiteLocalInclusion`: for `GL_n`, `ι_v` is
  `IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionGL`.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), §1.2, p. 7.
-/

public section
noncomputable section

open IsDedekindDomain HeightOneSpectrum Topology
open scoped RestrictedProduct

namespace TauCeti.AdelicPoints

section Bialgebra

variable {R K H : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Semiring H] [Bialgebra K H]

/-! ### The inclusion at a place -/

variable (R K H) in
/-- The inclusion at a finite place `v`, `ι_v : G(K_v) → G(𝔸_{K,f})`: the finite adelic point with
the given component at `v` and the identity point as component at every other place. -/
def finiteLocalInclusion (v : HeightOneSpectrum R) :
    LocalPoints R K H v →* FiniteAdelicPoints R K H :=
  ((finiteAwayContinuousMulEquiv R K H (Set.finite_singleton v)).symm.toMonoidHom.comp
    (MonoidHom.inl _ _)).comp
      (MulEquiv.piUnique fun w : ({v} : Set (HeightOneSpectrum R)) ↦
        LocalPoints R K H w.val).symm.toMonoidHom

variable (v : HeightOneSpectrum R)

/-- The splitting off of `v` sends `ι_v(g)` to `(g, 1)`. -/
theorem finiteAwayContinuousMulEquiv_finiteLocalInclusion (g : LocalPoints R K H v) :
    finiteAwayContinuousMulEquiv R K H (Set.finite_singleton v) (finiteLocalInclusion R K H v g) =
      ((MulEquiv.piUnique fun w : ({v} : Set (HeightOneSpectrum R)) ↦
        LocalPoints R K H w.val).symm g, 1) :=
  (finiteAwayContinuousMulEquiv R K H (Set.finite_singleton v)).apply_symm_apply _

/-- The component of `ι_v(g)` at `v` is `g`. -/
@[simp]
theorem finiteLocalProjection_finiteLocalInclusion_self (g : LocalPoints R K H v) :
    finiteLocalProjection R K H v (finiteLocalInclusion R K H v g) = g := by
  rw [← finiteAwayContinuousMulEquiv_apply_fst (Set.finite_singleton v) _ ⟨v, rfl⟩,
    finiteAwayContinuousMulEquiv_finiteLocalInclusion]
  exact (MulEquiv.piUnique fun w : ({v} : Set (HeightOneSpectrum R)) ↦
    LocalPoints R K H w.val).apply_symm_apply g

/-- The projection of `ι_v(g)` away from `v` is the identity point. -/
@[simp]
theorem finiteAwayProjection_finiteLocalInclusion (g : LocalPoints R K H v) :
    finiteAwayProjection R K H {v} (finiteLocalInclusion R K H v g) = 1 := by
  rw [← finiteAwayContinuousMulEquiv_apply_snd (Set.finite_singleton v),
    finiteAwayContinuousMulEquiv_finiteLocalInclusion]

variable {v}

/-- The component of `ι_v(g)` at a place `w ≠ v` is the identity point. -/
@[simp]
theorem finiteLocalProjection_finiteLocalInclusion_of_ne {w : HeightOneSpectrum R} (hw : w ≠ v)
    (g : LocalPoints R K H v) :
    finiteLocalProjection R K H w (finiteLocalInclusion R K H v g) = 1 := by
  refine WithConv.ext <| AlgHom.ext fun h ↦ ?_
  have h₁ := congrArg (fun y : FiniteAwayPoints R K H {v} ↦ y h ⟨w, hw⟩)
    (finiteAwayProjection_finiteLocalInclusion v g)
  rw [finiteAwayProjection_apply_apply, FiniteAdeleRing.restrictAway_apply] at h₁
  rw [finiteLocalProjection_apply_apply, h₁, AlgHom.convOne_apply, AlgHom.convOne_apply,
    FiniteAdeleRing.Away.algebraMap_apply]
  -- the coercion `K → K_w` is by definition the structure map
  rfl

/-- The components of `ι_v(g)`. -/
theorem finiteLocalProjection_finiteLocalInclusion [DecidableEq (HeightOneSpectrum R)]
    (w : HeightOneSpectrum R) (g : LocalPoints R K H v) :
    finiteLocalProjection R K H w (finiteLocalInclusion R K H v g) =
      Pi.mulSingle (M := fun u ↦ LocalPoints R K H u) v g w := by
  obtain rfl | hw := eq_or_ne w v
  · simp
  · simp [hw]

/-- The value of `ι_v(g)` at a coordinate function `h` has component `g(h)` at `v`. -/
theorem finiteLocalInclusion_apply_apply_self (g : LocalPoints R K H v) (h : H) :
    finiteLocalInclusion R K H v g h v = g h := by
  rw [← finiteLocalProjection_apply_apply, finiteLocalProjection_finiteLocalInclusion_self]

/-- The value of `ι_v(g)` at a coordinate function `h` has as component at a place `w ≠ v` the
counit of `h`, the value of the identity point: `0` at the coordinate of the additive group, and
`1` at the coordinate of the multiplicative group. -/
theorem finiteLocalInclusion_apply_apply_of_ne {w : HeightOneSpectrum R} (hw : w ≠ v)
    (g : LocalPoints R K H v) (h : H) :
    finiteLocalInclusion R K H v g h w =
      algebraMap K (w.adicCompletion K) (Coalgebra.counit h) := by
  rw [← finiteLocalProjection_apply_apply, finiteLocalProjection_finiteLocalInclusion_of_ne hw,
    AlgHom.convOne_apply]

variable (v)

/-- The component at `v` is a left inverse of the inclusion at `v`. -/
theorem leftInverse_finiteLocalProjection_finiteLocalInclusion :
    Function.LeftInverse (finiteLocalProjection R K H v) (finiteLocalInclusion R K H v) :=
  finiteLocalProjection_finiteLocalInclusion_self v

/-- The inclusion at `v` is injective. -/
theorem finiteLocalInclusion_injective : Function.Injective (finiteLocalInclusion R K H v) :=
  (leftInverse_finiteLocalProjection_finiteLocalInclusion v).injective

/-- The inclusion at `v` is continuous. -/
@[fun_prop]
theorem continuous_finiteLocalInclusion : Continuous (finiteLocalInclusion R K H v) :=
  (finiteAwayContinuousMulEquiv R K H (Set.finite_singleton v)).symm.continuous.comp <|
    (Homeomorph.piUnique fun w : ({v} : Set (HeightOneSpectrum R)) ↦
      LocalPoints R K H w.val).symm.continuous.prodMk continuous_const

/-- **The inclusion at `v` is a closed embedding.** -/
theorem isClosedEmbedding_finiteLocalInclusion :
    IsClosedEmbedding (finiteLocalInclusion R K H v) :=
  (leftInverse_finiteLocalProjection_finiteLocalInclusion v).isClosedEmbedding
    (continuous_finiteLocalProjection v) (continuous_finiteLocalInclusion v)

/-- **The image of the inclusion at `v`** consists of the points whose component at every place
other than `v` is the identity point. -/
theorem range_finiteLocalInclusion :
    Set.range (finiteLocalInclusion R K H v) =
      {x | ∀ w ≠ v, finiteLocalProjection R K H w x = 1} := by
  refine Set.Subset.antisymm (Set.range_subset_iff.2 fun g w hw ↦
    finiteLocalProjection_finiteLocalInclusion_of_ne hw g)
    fun x hx ↦ ⟨finiteLocalProjection R K H v x, finiteAdelicPoints_ext fun w ↦ ?_⟩
  obtain rfl | hw := eq_or_ne w v
  · simp
  · rw [finiteLocalProjection_finiteLocalInclusion_of_ne hw, hx w hw]

variable {v}

/-! ### Commutation and products over finitely many places -/

/-- **Points supported at `v` commute with the points trivial at `v`.** -/
theorem commute_finiteLocalInclusion (g : LocalPoints R K H v) {y : FiniteAdelicPoints R K H}
    (hy : finiteLocalProjection R K H v y = 1) : Commute (finiteLocalInclusion R K H v g) y := by
  refine commute_of_forall_commute_finiteLocalProjection fun w ↦ ?_
  obtain rfl | hw := eq_or_ne w v
  · rw [hy]
    exact Commute.one_right _
  · rw [finiteLocalProjection_finiteLocalInclusion_of_ne hw]
    exact Commute.one_left _

/-- Points supported at different places commute. -/
theorem commute_finiteLocalInclusion_of_ne {w : HeightOneSpectrum R} (hw : v ≠ w)
    (g : LocalPoints R K H v) (g' : LocalPoints R K H w) :
    Commute (finiteLocalInclusion R K H v g) (finiteLocalInclusion R K H w g') :=
  commute_finiteLocalInclusion g (finiteLocalProjection_finiteLocalInclusion_of_ne hw g')

/-- Points supported at different places commute pairwise, in the form needed for their product over
a finite set of places. -/
theorem pairwise_commute_finiteLocalInclusion (T : Set (HeightOneSpectrum R))
    (g : ∀ v, LocalPoints R K H v) :
    T.Pairwise (Function.onFun Commute fun v ↦ finiteLocalInclusion R K H v (g v)) :=
  fun _ _ _ _ h ↦ commute_finiteLocalInclusion_of_ne h _ _

/-- **The components of a product of points supported at different places**: the product of the
`ι_v(g_v)` over a finite set `T` of places, which does not depend on the order of the factors, has
component `g_w` at `w ∈ T` and the identity point elsewhere. -/
theorem finiteLocalProjection_noncommProd_finiteLocalInclusion
    [DecidableEq (HeightOneSpectrum R)] (T : Finset (HeightOneSpectrum R))
    (g : ∀ v, LocalPoints R K H v) (w : HeightOneSpectrum R) :
    finiteLocalProjection R K H w (T.noncommProd (fun v ↦ finiteLocalInclusion R K H v (g v))
      (pairwise_commute_finiteLocalInclusion _ g)) = if w ∈ T then g w else 1 := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert v T hv ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hv, map_mul, ih]
    obtain rfl | hw := eq_or_ne w v
    · simp [hv]
    · simp [hw]

/-! ### Naturality -/

section Naturality

variable {H' : Type*} [Semiring H'] [Bialgebra K H']

/-- The inclusion at `v` commutes with the maps on points induced by a homomorphism of affine
groups. -/
theorem mapDomain_finiteLocalInclusion (φ : H →ₐc[K] H') (g : LocalPoints R K H' v) :
    BialgHom.mapDomain φ (finiteLocalInclusion R K H' v g) =
      finiteLocalInclusion R K H v (BialgHom.mapDomain φ g) := by
  refine finiteAdelicPoints_ext fun w ↦ ?_
  rw [finiteLocalProjection_mapDomain]
  obtain rfl | hw := eq_or_ne w v
  · simp only [finiteLocalProjection_finiteLocalInclusion_self]
  · simp only [finiteLocalProjection_finiteLocalInclusion_of_ne hw, map_one]

end Naturality

end Bialgebra

/-! ### The splitting along the component at a place -/

section HopfAlgebra

variable {R K H : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Semiring H] [HopfAlgebra K H] (v : HeightOneSpectrum R)

/-- The image of the inclusion at `v` is the intersection of the kernels of the components at the
other places. -/
theorem range_finiteLocalInclusion_eq_iInf_ker :
    (finiteLocalInclusion R K H v).range =
      ⨅ (w : HeightOneSpectrum R) (_ : w ≠ v), (finiteLocalProjection R K H w).ker := by
  refine SetLike.coe_injective ?_
  rw [MonoidHom.coe_range, range_finiteLocalInclusion]
  ext x
  simp

variable (R K H) in
/-- **The points away from `v` as the kernel of the component at `v`**: the identity extension
`e_v` as an isomorphism of topological groups `G(𝔸_{K,f}^{v}) ≃ₜ* ker p_v`. -/
def finiteAwayKerContinuousMulEquiv :
    FiniteAwayPoints R K H {v} ≃ₜ* (finiteLocalProjection R K H v).ker where
  toFun y := ⟨finiteAwayInclusion R K H (Set.finite_singleton v) y,
    finiteLocalProjection_finiteAwayInclusion_of_mem _ (Set.mem_singleton v) y⟩
  invFun x := finiteAwayProjection R K H {v} x
  left_inv y := finiteAwayProjection_finiteAwayInclusion _ y
  right_inv x := Subtype.ext <| finiteAwayInclusion_finiteAwayProjection _ <| by
    rintro w rfl
    exact x.property
  map_mul' x y := Subtype.ext <| map_mul _ x y
  continuous_toFun := (continuous_finiteAwayInclusion _).subtype_mk _
  continuous_invFun := continuous_finiteAwayProjection.comp continuous_subtypeVal

@[simp]
theorem coe_finiteAwayKerContinuousMulEquiv_apply (y : FiniteAwayPoints R K H {v}) :
    (finiteAwayKerContinuousMulEquiv R K H v y : FiniteAdelicPoints R K H) =
      finiteAwayInclusion R K H (Set.finite_singleton v) y :=
  (rfl)

@[simp]
theorem finiteAwayKerContinuousMulEquiv_symm_apply (x : (finiteLocalProjection R K H v).ker) :
    (finiteAwayKerContinuousMulEquiv R K H v).symm x = finiteAwayProjection R K H {v} x :=
  (rfl)

/-- The point `ι_v(p_v(x))⁻¹ x` has trivial component at `v`. -/
private theorem inv_finiteLocalInclusion_mul_mem_ker (x : FiniteAdelicPoints R K H) :
    (finiteLocalInclusion R K H v (finiteLocalProjection R K H v x))⁻¹ * x ∈
      (finiteLocalProjection R K H v).ker := by
  simp [MonoidHom.mem_ker]

variable (R K H) in
/-- **Splitting a finite adelic point into its part at `v` and its part away from `v`**: the
isomorphism of topological groups `G(𝔸_{K,f}) ≃ₜ* G(K_v) × ker p_v`,
`x ↦ (p_v(x), ι_v(p_v(x))⁻¹ x)`, with inverse `(g, y) ↦ ι_v(g) y`. -/
def finiteLocalProdKerContinuousMulEquiv :
    FiniteAdelicPoints R K H ≃ₜ* LocalPoints R K H v × (finiteLocalProjection R K H v).ker where
  toFun x := (finiteLocalProjection R K H v x, ⟨_, inv_finiteLocalInclusion_mul_mem_ker v x⟩)
  invFun p := finiteLocalInclusion R K H v p.1 * p.2
  left_inv x := mul_inv_cancel_left _ x
  right_inv p := by
    have hp : finiteLocalProjection R K H v p.2 = 1 := p.2.property
    ext1
    · simp [hp]
    · exact Subtype.ext <| by simp [hp]
  map_mul' x y := by
    refine Prod.ext (map_mul _ x y) <| Subtype.ext ?_
    -- `ι_v(p_v(y))` commutes with the part of `x` away from `v`.
    have h := (commute_finiteLocalInclusion (finiteLocalProjection R K H v y)
      (inv_finiteLocalInclusion_mul_mem_ker v x)).inv_left.eq
    rw [Prod.snd_mul, Subgroup.coe_mul]
    dsimp only
    rw [map_mul, map_mul, mul_inv_rev, mul_assoc, ← mul_assoc _ x y, ← mul_assoc, h, mul_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem finiteLocalProdKerContinuousMulEquiv_apply_fst (x : FiniteAdelicPoints R K H) :
    (finiteLocalProdKerContinuousMulEquiv R K H v x).1 = finiteLocalProjection R K H v x :=
  (rfl)

@[simp]
theorem coe_finiteLocalProdKerContinuousMulEquiv_apply_snd (x : FiniteAdelicPoints R K H) :
    ((finiteLocalProdKerContinuousMulEquiv R K H v x).2 : FiniteAdelicPoints R K H) =
      (finiteLocalInclusion R K H v (finiteLocalProjection R K H v x))⁻¹ * x :=
  (rfl)

@[simp]
theorem finiteLocalProdKerContinuousMulEquiv_symm_apply
    (p : LocalPoints R K H v × (finiteLocalProjection R K H v).ker) :
    (finiteLocalProdKerContinuousMulEquiv R K H v).symm p =
      finiteLocalInclusion R K H v p.1 * p.2 :=
  (rfl)

/-- The part away from `v` of a finite adelic point is the identity extension of its projection
away from `v`: the splitting along the component at `v` is the splitting off of the place `v`,
followed by the identity extension on the second factor. -/
theorem finiteLocalProdKerContinuousMulEquiv_apply_snd (x : FiniteAdelicPoints R K H) :
    (finiteLocalProdKerContinuousMulEquiv R K H v x).2 =
      finiteAwayKerContinuousMulEquiv R K H v (finiteAwayProjection R K H {v} x) := by
  rw [← ContinuousMulEquiv.symm_apply_eq, finiteAwayKerContinuousMulEquiv_symm_apply,
    coe_finiteLocalProdKerContinuousMulEquiv_apply_snd, map_mul, map_inv,
    finiteAwayProjection_finiteLocalInclusion, inv_one, one_mul]

end HopfAlgebra

/-! ### The general linear group -/

section GeneralLinear

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (n : ℕ) (v : HeightOneSpectrum R)

open GeneralLinear

/-- For `GL_n`, the component at `v` is the matrix of the components at `v` of the entries. -/
theorem pointsMulEquiv_finiteLocalProjection
    (x : FiniteAdelicPoints R K (coordinateHopfAlgebra K n)) :
    pointsMulEquiv n (finiteLocalProjection R K _ v x) =
      Matrix.GeneralLinearGroup.map (FiniteAdeleRing.proj K v : _ →+* v.adicCompletion K)
        (pointsMulEquiv n x) := by
  rw [finiteLocalProjection_def]
  exact pointsMulEquiv_mapValue n (FiniteAdeleRing.proj K v).toAlgHom x

/-- **For `GL_n`, the inclusion at `v`** sends an invertible matrix `g` over `K_v` to the matrix
over the finite adeles with component `g` at `v` and the identity matrix elsewhere. -/
theorem pointsMulEquiv_finiteLocalInclusion
    (g : LocalPoints R K (coordinateHopfAlgebra K n) v) :
    pointsMulEquiv n (finiteLocalInclusion R K _ v g) =
      FiniteAdeleRing.ofAdicCompletionGL K v (pointsMulEquiv n g) := by
  rw [← MulEquiv.eq_symm_apply]
  refine finiteAdelicPoints_ext fun w ↦ (pointsMulEquiv n).injective ?_
  rw [pointsMulEquiv_finiteLocalProjection n w ((pointsMulEquiv n).symm _),
    MulEquiv.apply_symm_apply]
  obtain rfl | hw := eq_or_ne w v
  · rw [finiteLocalProjection_finiteLocalInclusion_self,
      FiniteAdeleRing.map_proj_ofAdicCompletionGL_self]
  · rw [finiteLocalProjection_finiteLocalInclusion_of_ne hw, map_one,
      FiniteAdeleRing.map_proj_ofAdicCompletionGL_of_ne hw]

end GeneralLinear

end TauCeti.AdelicPoints

/-! ### Comparison with the restricted product of the local points -/

namespace TauCeti.IntegralModel.SIntegerModel

open AdelicPoints

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type u} [CommRing H] [HopfAlgebra K H]
  {S : Set (HeightOneSpectrum R)} (M : SIntegerModel R K H S) (hS : S.Finite)

/-- In the restricted product of the local points, the inclusion at `v` is the inclusion
`RestrictedProduct.mulSingleMonoidHom` of the factor at `v`. -/
theorem restrictedProductContinuousMulEquiv_finiteLocalInclusion
    [DecidableEq (HeightOneSpectrum R)] (v : HeightOneSpectrum R) (g : LocalPoints R K H v) :
    M.restrictedProductContinuousMulEquiv hS (finiteLocalInclusion R K H v g) =
      RestrictedProduct.mulSingleMonoidHom M.level v g := by
  ext w : 1
  rw [restrictedProductContinuousMulEquiv_apply, finiteLocalProjection_finiteLocalInclusion]
  -- the coordinates of `RestrictedProduct.mulSingle` are by definition those of `Pi.mulSingle`
  rfl

end TauCeti.IntegralModel.SIntegerModel
