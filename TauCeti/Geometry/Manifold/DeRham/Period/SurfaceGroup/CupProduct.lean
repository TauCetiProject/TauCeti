/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Period.SurfaceGroup.Transgression
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.CupPairing
import TauCeti.Geometry.Manifold.DeRham.AddCircle.Logarithm
import TauCeti.Geometry.Manifold.DeRham.AddCircle.TorusDegree
import TauCeti.Geometry.Manifold.DeRham.Integration.Bijective
import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph
import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.CupProduct
import TauCeti.Geometry.Manifold.SmoothSingular.Torus
import TauCeti.GroupTheory.SurfaceGroup.LowGenus

/-!
# Integration over a surface is the cup product evaluated on the fundamental chain

Let `M` be a closed connected oriented surface with an isomorphism `e : S⁺(g, 0) ≃* π₁(M, b₀)` from
the closed orientable surface group. Let `V` be a local system on `M`, given by operators `L_γ`,
with an invariant bilinear form `κ`, and let `f`, `f'` be `V`-valued functions on the universal
cover `p : X → M` with `f(γ x) = L_γ f(x) + c(γ)` and `f'(γ x) = L_γ f'(x) + c'(γ)`. If `ζ` is the
two-form on `M` whose pullback is `κ(df ∧ df')`, then

`∫_M ζ = ± (γ, δ) ↦ κ(c(γ), L_γ c'(δ))` evaluated on the fundamental two-chain of the relator,

with a sign `TauCeti.fundamentalChainSign o e` which depends only on the orientation `o` and on `e`
(`TauCeti.integralTopForm_eq_fundamentalChainSign_mul_evalFundamentalChain_cup`). So wedge, `κ` and
integration are the cup product, `κ` and evaluation on the fundamental class of the group. More
generally, the integral of any two-form `ζ` with a transgression `T` is, with the same sign, the
value of the cochain of `T` on the fundamental chain
(`TauCeti.UniversalCover.Transgression.integralTopForm_eq`).

## The argument

The integral and the value on the fundamental chain are proportional
(`TauCeti.UniversalCover.Transgression.evalFundamentalChain_mul_integralTopForm_comm`), so the
constant has to be computed. For `g = 0` the surface is simply connected and a form with a
transgression is exact. For `g > 0` the constant is tested on products of circle-valued maps.

* A character `P : π₁(M, b₀) → ℤ` is realized by a smooth map `f : M → ℝ / ℤ` with a logarithm `F`
  on the universal cover such that `F(γ x) = F(x) + P(γ)` (`TauCeti.LogCircleMap`). For two such
  maps, `∫_M f^* dt ∧ f'^* dt` is the degree of `(f, f') : M → ℝ / ℤ × ℝ / ℤ`, an integer, and the
  value on the fundamental chain is the integer obtained from `(γ, δ) ↦ P(γ) P'(δ)`.
* For the characters dual to `a₁` and `b₁` this value is `1`, so the constant is an integer `c`.
* By Poincaré duality for the integral cup product, there are classes in `H¹(M; ℤ)` whose cup
  product is `±1` on `[M]`. They are pulled back from the angular class of the circle along maps
  `f`, `f'`, so the degree of `(f, f')` is `±1`. It is a multiple of `c`, so `c = ±1`.

## Main definitions

* `TauCeti.fundamentalChainSign`: the sign of the comparison.

## Main results

* `TauCeti.UniversalCover.Transgression.integralTopForm_eq`: integrals of transgressed forms are
  values on the fundamental chain, up to the sign.
* `TauCeti.integralTopForm_eq_fundamentalChainSign_mul_evalFundamentalChain_cup`: the
  formula for products in a local system.
* `TauCeti.fundamentalChainSign_of_genus_zero`: in genus zero the sign is `1`.
* `TauCeti.fundamentalChainSign_neg`: in positive genus, reversing the orientation changes the sign.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Adv. Math. 54 (1984),
  200–225, §1 (the cup product pairing and the fundamental class of a surface group).
* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982, Chapter II
  §§3–5 and Chapter V (the fundamental class of a surface group and cup products).
* G. E. Bredon, *Topology and Geometry*, Graduate Texts in Mathematics 139, Springer, 1993,
  Chapter VI (Poincaré duality and cup products).
-/

public section

noncomputable section

open CategoryTheory Function MonoidalCategory Module AlgebraicTopology
open TauCeti.HurewiczOne TauCeti.TopCat TauCeti.UniversalCover
open scoped ContDiff Manifold

-- The cup pairing with unit coefficients is taken with the `ℤ`-linear structure
-- `ModuleCat.instLinear`; instance search would find `Linear.preadditiveIntLinear`.
attribute [local instance 1100] ModuleCat.instLinear

namespace TauCeti

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] {b₀ : M}

/-! ### The integral of a product of circle maps -/

section Degree

variable [CompactSpace M] [PathConnectedSpace M] (o : Manifold.Orientation I M (Fin 2))
  {P Q : FundamentalGroup M b₀ →* Multiplicative ℤ}

/-- The wedge product `f^* dt ∧ f'^* dt`. -/
private def LogCircleMap.wedge (f : LogCircleMap I b₀ P) (f' : LogCircleMap I b₀ Q) :
    SmoothForm I M ℝ 2 :=
  SmoothForm.wedge f.form.val f'.form.val

/-- The transgression of `f^* dt ∧ f'^* dt` given by the logarithms of `f` and `f'`. -/
private def LogCircleMap.transgression (f : LogCircleMap I b₀ P) (f' : LogCircleMap I b₀ Q) :
    Transgression b₀ (f.wedge f') :=
  .ofEquivariant (κ := ContinuousLinearMap.mul ℝ ℝ) (L := fun _ ↦ .id ℝ ℝ)
    (f := SmoothForm.ofFunction f.log) (f' := SmoothForm.ofFunction f'.log)
    (c := fun γ ↦ ((P γ).toAdd : ℝ)) (c' := fun γ ↦ ((Q γ).toAdd : ℝ)) (fun _ _ _ ↦ rfl)
    (fun γ x ↦ by simpa using f.log_smul γ x) (fun γ x ↦ by simpa using f'.log_smul γ x) (by
      have h := SmoothForm.mpullback_wedge proj (contMDiff_proj b₀) f.form.val f'.form.val
      refine h.trans ?_
      rw [f.mpullback_proj_form, f'.mpullback_proj_form, SmoothForm.wedge_def])

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] [PathConnectedSpace M] in
/-- The cochain of the transgression of `f^* dt ∧ f'^* dt` is `(γ, δ) ↦ P(γ) Q(δ)`. -/
private theorem LogCircleMap.cochain_transgression (f : LogCircleMap I b₀ P)
    (f' : LogCircleMap I b₀ Q) (x : UniversalCover b₀) (γ δ : FundamentalGroup M b₀) :
    (f.transgression f').cochain x γ δ = (((P γ).toAdd * (Q δ).toAdd : ℤ) : ℝ) := by
  refine (Transgression.cochain_ofEquivariant _ (fun _ _ _ ↦ rfl) _ _ _ x γ δ).trans ?_
  simp

omit [PathConnectedSpace M] in
/-- The integral of `f^* dt ∧ f'^* dt` is the degree of `(f, f')` as a map to the torus. -/
private theorem LogCircleMap.exists_integralTopForm_wedge [ChartedSpace E M]
    (hE : finrank ℝ E = 1 + 1) (f : LogCircleMap I b₀ P) (f' : LogCircleMap I b₀ Q) :
    ∃ n : ℤ, integralTopForm o (f.wedge f').val = n ∧
      ContinuousMap.singularHomologyMap ℤ 2 (f.toContinuousMap.prodMk f'.toContinuousMap)
        ((o.toHomologicalOrientation hE).intFundamentalClass hE) =
          n • addCircleProdFundamentalClass 1 1 := by
  rw [wedge, coe_form, coe_form]
  exact exists_integralTopForm_wedge_mpullback_timeForm hE o f.contMDiff f'.contMDiff

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] [PathConnectedSpace M] in
/-- If `(f, f')_* z = n [T]` on the torus `T`, then `f^* θ ⌣ f'^* θ` takes on `z` a multiple of `n`
as its value. -/
private theorem LogCircleMap.dvd_singularCupPairing_angularClass (f : LogCircleMap I b₀ P)
    (f' : LogCircleMap I b₀ Q) {n : ℤ} {z : ((singularChains ℤ).obj (TopCat.of M)).homology 2}
    (hz : ContinuousMap.singularHomologyMap ℤ 2 (f.toContinuousMap.prodMk f'.toContinuousMap) z =
      n • addCircleProdFundamentalClass 1 1) :
    n ∣ (TopCat.of M).singularCupPairing ℤ (p := 1) (q := 1) (n := 2) rfl z f.angularClass
      f'.angularClass := by
  let fst : C(AddCircle (1 : ℝ) × AddCircle (1 : ℝ), AddCircle (1 : ℝ)) := .fst
  let snd : C(AddCircle (1 : ℝ) × AddCircle (1 : ℝ), AddCircle (1 : ℝ)) := .snd
  let u := TopCat.singularCohomologyMap (TopCat.ofHom fst) 1 (AddCircle.angularClass 1)
  let v := TopCat.singularCohomologyMap (TopCat.ofHom snd) 1 (AddCircle.angularClass 1)
  have hfst : fst.comp (f.toContinuousMap.prodMk f'.toContinuousMap) = f.toContinuousMap :=
    ContinuousMap.ext fun _ ↦ rfl
  have hsnd : snd.comp (f.toContinuousMap.prodMk f'.toContinuousMap) = f'.toContinuousMap :=
    ContinuousMap.ext fun _ ↦ rfl
  have hu : f.angularClass = TopCat.singularCohomologyMap
      (TopCat.ofHom (f.toContinuousMap.prodMk f'.toContinuousMap)) 1 u := by
    rw [← CategoryTheory.comp_apply, ← TopCat.singularCohomologyMap_comp, ← TopCat.ofHom_comp,
      hfst, f.angularClass_def]
  have hv : f'.angularClass = TopCat.singularCohomologyMap
      (TopCat.ofHom (f.toContinuousMap.prodMk f'.toContinuousMap)) 1 v := by
    rw [← CategoryTheory.comp_apply, ← TopCat.singularCohomologyMap_comp, ← TopCat.ofHom_comp,
      hsnd, f'.angularClass_def]
  rw [ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map] at hz
  rw [hu, hv]
  -- Evaluation of a class of degree two, as a linear map on the homology of the torus.
  let φ := ((TopCat.of (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))).singularKronecker ℤ 2
    ((TopCat.of _).singularCup ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom
      1 1 2 rfl u v)).hom
  exact ⟨φ (addCircleProdFundamentalClass 1 1),
    (TopCat.singularCupPairing_naturality ℤ
      (TopCat.ofHom (f.toContinuousMap.prodMk f'.toContinuousMap)) (p := 1) (q := 1) (n := 2)
      rfl z u v).trans ((TopCat.singularCupPairing_apply ..).trans
        ((congrArg φ hz).trans ((map_zsmul φ n _).trans (smul_eq_mul _ _))))⟩

/-- By Poincaré duality, some pair of circle maps has degree `±1`, as soon as some character takes
the value one. -/
private theorem exists_circleMap_isUnit_integralTopForm
    (P₀ : FundamentalGroup M b₀ →* Multiplicative ℤ) (γ₀ : FundamentalGroup M b₀)
    (hP₀ : (P₀ γ₀).toAdd = 1) :
    ∃ (P Q : FundamentalGroup M b₀ →* Multiplicative ℤ) (f : LogCircleMap I b₀ P)
      (f' : LogCircleMap I b₀ Q) (n : ℤ), IsUnit n ∧ integralTopForm o (f.wedge f').val = n := by
  let _ : ChartedSpace E M := I.toHomeomorph.chartedSpaceComp M
  have hE : finrank ℝ E = 1 + 1 := by simpa using o.card_eq.symm
  obtain ⟨f'⟩ := LogCircleMap.nonempty (I := I) P₀
  obtain ⟨u, hu⟩ := (o.toHomologicalOrientation
    hE).exists_forall_singularCupPairing_eq_singularKronecker hE (p := 1) (q := 1) rfl
      (hurewiczHomologyAddEquiv (X := .of M) b₀ (.refl ℤ) (.ofMul (Group.Abelianization.of γ₀)))
  obtain ⟨P, f, rfl⟩ := LogCircleMap.exists_angularClass_eq I b₀ u
  obtain ⟨n, hn, hk⟩ := f.exists_integralTopForm_wedge o hE f'
  refine ⟨P, P₀, f, f', n, ?_, hn⟩
  have h := (hu f'.angularClass).trans (f'.singularKronecker_angularClass γ₀)
  rw [hP₀] at h
  exact isUnit_of_dvd_unit (h ▸ f.dvd_singularCupPairing_angularClass f' hk) isUnit_one.neg

end Degree

/-! ### The integral is the value on the fundamental chain, up to a sign -/

section Sign

variable [CompactSpace M] {ζ : SmoothForm I M ℝ 2} {g : ℕ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- On a simply connected manifold, a two-form with a transgression is exact. -/
private theorem mem_exactForms_of_subsingleton [PathConnectedSpace M]
    [Subsingleton (FundamentalGroup M b₀)]
    (T : Transgression b₀ ζ) : ζ ∈ exactForms I M 2 := by
  -- The projection of the universal cover is a diffeomorphism.
  have hinj : Injective (proj : UniversalCover b₀ → M) := fun x y hxy ↦ by
    obtain ⟨γ, rfl⟩ := UniversalCover.proj_eq_iff_mem_orbit.mp hxy
    simp [Subsingleton.elim γ 1]
  let Φ := (UniversalCover.isLocalDiffeomorph_proj (I := I) (n := ∞) b₀).diffeomorphOfBijective
    ⟨hinj, UniversalCover.proj_surjective⟩
  have hΦp : ⇑Φ = proj := IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _
  have hΦ : proj ∘ Φ.symm = id := hΦp ▸ funext Φ.apply_symm_apply
  rw [exactForms_succ]
  refine ⟨SmoothForm.mpullback Φ.symm Φ.symm.contMDiff T.primitive, ?_⟩
  rw [SmoothForm.mextDerivₗ_mpullback, T.mextDerivₗ_primitive, SmoothForm.mpullback_mpullback]
  refine Subtype.ext ?_
  rw [SmoothForm.coe_mpullback, hΦ, mpullback_id]

variable [ConnectedSpace M] (o : Manifold.Orientation I M (Fin 2))
  (e : SurfaceGroup.Orientable g 0 ≃* FundamentalGroup M b₀)

omit [I.Boundaryless] in
/-- The circle maps dual to the first handle: the value of their transgression on the fundamental
chain is one. -/
private theorem exists_transgression_eval_eq_one (hg : 0 < g) :
    ∃ (P Q : FundamentalGroup M b₀ →* Multiplicative ℤ) (f : LogCircleMap I b₀ P)
      (f' : LogCircleMap I b₀ Q) (γ₀ : FundamentalGroup M b₀), (P γ₀).toAdd = 1 ∧
      ∀ x, SurfaceGroup.Orientable.evalFundamentalChain
        (fun γ δ ↦ (f.transgression f').cochain x (e γ) (e δ)) = 1 := by
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  let j : Fin g := ⟨0, hg⟩
  let α : Fin g → Multiplicative ℤ := fun i ↦ .ofAdd (if i = j then 1 else 0)
  let PA : SurfaceGroup.Orientable g 0 →* Multiplicative ℤ :=
    SurfaceGroup.Orientable.lift α 1 1 (by
      rw [SurfaceGroup.orientableWord_of_commute fun _ ↦ .all _ _]; simp)
  let PB : SurfaceGroup.Orientable g 0 →* Multiplicative ℤ :=
    SurfaceGroup.Orientable.lift 1 α 1 (by
      rw [SurfaceGroup.orientableWord_of_commute fun _ ↦ .all _ _]; simp)
  obtain ⟨f⟩ := LogCircleMap.nonempty (I := I) (PA.comp e.symm.toMonoidHom)
  obtain ⟨f'⟩ := LogCircleMap.nonempty (I := I) (PB.comp e.symm.toMonoidHom)
  refine ⟨_, _, f, f', e (.a g 0 j), by simp [PA, α], fun x ↦ ?_⟩
  have h := SurfaceGroup.Orientable.evalFundamentalChain_mul_eq_one (R := ℤ) j (P := PA) (Q := PB)
    (by simp [PA, α]) (by simp [PB]) (by simp [PB, α])
  have h' := congrArg (Int.castAddHom ℝ) h
  rw [SurfaceGroup.Orientable.map_evalFundamentalChain] at h'
  refine Eq.trans (congrArg _ (funext₂ fun γ δ ↦ ?_)) (h'.trans (by simp))
  rw [LogCircleMap.cochain_transgression]
  simp

/-- The integrals of transgressed forms are the values on the fundamental chain, up to one sign. -/
private theorem exists_units_integralTopForm_eq :
    ∃ ε : ℤˣ, ∀ (ζ : SmoothForm I M ℝ 2) (T : Transgression b₀ ζ) (x : UniversalCover b₀),
      integralTopForm o ζ.val = ((ε : ℤ) : ℝ) *
        SurfaceGroup.Orientable.evalFundamentalChain fun γ δ ↦ T.cochain x (e γ) (e δ) := by
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have : Subsingleton (FundamentalGroup M b₀) := e.symm.injective.subsingleton
    refine ⟨1, fun ζ T x ↦ ?_⟩
    rw [(mem_exactForms_iff_integralTopForm_eq_zero o).1 (mem_exactForms_of_subsingleton T),
      SurfaceGroup.Orientable.evalFundamentalChain_eq_zero_of_genus_zero, mul_zero]
  obtain ⟨P, Q, f, f', γ₀, hγ₀, hf⟩ := exists_transgression_eval_eq_one (I := I) e hg
  obtain ⟨P', Q', k, k', n, hn, hk⟩ := exists_circleMap_isUnit_integralTopForm o P γ₀ hγ₀
  let _ : ChartedSpace E M := I.toHomeomorph.chartedSpaceComp M
  obtain ⟨c, hc, -⟩ := f.exists_integralTopForm_wedge o (by simpa using o.card_eq.symm) f'
  -- The constant of proportionality is the integer `c`, by the normalized pair `f`, `f'`.
  have key (ζ : SmoothForm I M ℝ 2) (T : Transgression b₀ ζ) (x : UniversalCover b₀) :
      integralTopForm o ζ.val = (c : ℝ) *
        SurfaceGroup.Orientable.evalFundamentalChain fun γ δ ↦ T.cochain x (e γ) (e δ) := by
    have h := (f.transgression f').evalFundamentalChain_mul_integralTopForm_comm o e T x
    rw [hf, hc, one_mul] at h
    rw [h, mul_comm]
  -- It is a unit, because the unit `n` is a multiple of it.
  have hcu : IsUnit c := by
    obtain ⟨x⟩ : Nonempty (UniversalCover b₀) := inferInstance
    have h := key _ (k.transgression k') x
    simp only [LogCircleMap.cochain_transgression] at h
    have h' := SurfaceGroup.Orientable.map_evalFundamentalChain (Int.castAddHom ℝ)
      fun γ δ ↦ (P' (e γ)).toAdd * (Q' (e δ)).toAdd
    simp only [Int.coe_castAddHom] at h'
    rw [hk, ← h', ← Int.cast_mul, Int.cast_inj] at h
    exact isUnit_of_mul_isUnit_left (h ▸ hn)
  exact ⟨hcu.unit, key⟩

open Classical in
/-- **The sign of an identification of `π₁(M)` with a surface group.** For a closed connected
oriented surface `M` and an isomorphism `e : S⁺(g, 0) ≃* π₁(M, b₀)`, this is `1` if integrals over
`M` are the values of transgressions on the fundamental chain of the relator, and `-1` otherwise. In
the second case they are minus these values
(`TauCeti.UniversalCover.Transgression.integralTopForm_eq`). For `g = 0` both sides vanish, and the
sign is `1`. -/
def fundamentalChainSign : ℤˣ :=
  if ∀ (ζ : SmoothForm I M ℝ 2) (T : Transgression b₀ ζ) (x : UniversalCover b₀),
    integralTopForm o ζ.val =
      SurfaceGroup.Orientable.evalFundamentalChain fun γ δ ↦ T.cochain x (e γ) (e δ) then 1 else -1

/-- **Integration is evaluation on the fundamental chain.** Let `M` be a closed connected oriented
surface whose fundamental group is identified with `S⁺(g, 0)`. The integral of a two-form `ζ` with a
transgression `T` is, up to the sign `fundamentalChainSign o e`, the value of the cochain of `T` on
the fundamental chain of the relator. The sign does not depend on `ζ` or `T`. -/
theorem UniversalCover.Transgression.integralTopForm_eq (T : Transgression b₀ ζ)
    (x : UniversalCover b₀) :
    integralTopForm o ζ.val = ((fundamentalChainSign o e : ℤ) : ℝ) *
      SurfaceGroup.Orientable.evalFundamentalChain fun γ δ ↦ T.cochain x (e γ) (e δ) := by
  rw [fundamentalChainSign]
  split_ifs with h
  · simpa using h ζ T x
  obtain ⟨ε, hε⟩ := exists_units_integralTopForm_eq o e
  obtain rfl : ε = -1 := (Int.units_eq_one_or ε).resolve_left fun h₁ ↦
    h fun ζ T x ↦ by simpa [h₁] using hε ζ T x
  exact hε ζ T x

/-- The sign is `1` exactly when integrals of transgressed forms are the values on the fundamental
chain. -/
theorem fundamentalChainSign_eq_one_iff : fundamentalChainSign o e = 1 ↔
    ∀ (ζ : SmoothForm I M ℝ 2) (T : Transgression b₀ ζ) (x : UniversalCover b₀),
      integralTopForm o ζ.val =
        SurfaceGroup.Orientable.evalFundamentalChain fun γ δ ↦ T.cochain x (e γ) (e δ) :=
  ⟨fun h ζ T x ↦ by simpa [h] using T.integralTopForm_eq o e x, fun h ↦ ite_eq_left h⟩

/-- In genus zero both sides of the comparison vanish, and the sign is `1`. -/
@[simp]
theorem fundamentalChainSign_of_genus_zero
    (e : SurfaceGroup.Orientable 0 0 ≃* FundamentalGroup M b₀) : fundamentalChainSign o e = 1 := by
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have : Subsingleton (FundamentalGroup M b₀) := e.symm.injective.subsingleton
  refine (fundamentalChainSign_eq_one_iff o e).2 fun ζ T x ↦ ?_
  rw [(mem_exactForms_iff_integralTopForm_eq_zero o).1 (mem_exactForms_of_subsingleton T),
    SurfaceGroup.Orientable.evalFundamentalChain_eq_zero_of_genus_zero]

/-- Reversing the orientation of a surface of positive genus changes the sign. -/
theorem fundamentalChainSign_neg (hg : 0 < g) :
    fundamentalChainSign (-o) e = -fundamentalChainSign o e := by
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨P, Q, f, f', -, -, hf⟩ := exists_transgression_eval_eq_one (I := I) e hg
  obtain ⟨x⟩ : Nonempty (UniversalCover b₀) := inferInstance
  have h := (f.transgression f').integralTopForm_eq o e x
  have h' := (f.transgression f').integralTopForm_eq (-o) e x
  rw [integralTopForm_neg, h, hf, mul_one, mul_one] at h'
  exact Units.ext (Int.cast_injective (α := ℝ) (by simpa using h'.symm))

section LocalSystem

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {κ : V →L[ℝ] V →L[ℝ] ℝ}
  {L : FundamentalGroup M b₀ → V →L[ℝ] V} {f f' : SmoothForm I (UniversalCover b₀) V 0}
  {c c' : FundamentalGroup M b₀ → V}

/-- **Wedge and integration are cup product and evaluation in a local system.** Let `M` be a closed
connected oriented surface with `e : S⁺(g, 0) ≃* π₁(M, b₀)`, and `L` an action of `π₁(M, b₀)` on `V`
preserving the bilinear form `κ`. Let `f`, `f'` be functions on the universal cover with
`f(γ x) = L_γ f(x) + c(γ)` and `f'(γ x) = L_γ f'(x) + c'(γ)`, and `ζ` the two-form on `M` which
pulls back to `κ(df ∧ df')`. Then `∫_M ζ` is, up to the sign `fundamentalChainSign o e`, the value
of the cup product `κ(c(γ), L_γ c'(δ))` on the fundamental chain. -/
theorem integralTopForm_eq_fundamentalChainSign_mul_evalFundamentalChain_cup
    (hL : ∀ γ v w, κ (L γ v) (L γ w) = κ v w)
    (hLm : ∀ γ δ v, L (γ * δ) v = L γ (L δ v))
    (hf : ∀ γ x, f.val (γ • x) 0 = L γ (f.val x 0) + c γ)
    (hf' : ∀ γ x, f'.val (γ • x) 0 = L γ (f'.val x 0) + c' γ)
    (hζ : SmoothForm.mpullback proj (contMDiff_proj b₀) ζ =
      SmoothForm.wedgeWith κ (mextDerivₗ I 0 f) (mextDerivₗ I 0 f')) :
    integralTopForm o ζ.val = ((fundamentalChainSign o e : ℤ) : ℝ) *
      SurfaceGroup.Orientable.evalFundamentalChain
        fun γ δ ↦ κ (c (e γ)) (L (e γ) (c' (e δ))) := by
  obtain ⟨x⟩ : Nonempty (UniversalCover b₀) := inferInstance
  simpa only [Transgression.cochain_ofEquivariant hL hLm hf hf' hζ] using
    (Transgression.ofEquivariant hL hf hf' hζ).integralTopForm_eq o e x

end LocalSystem

end Sign

end TauCeti
