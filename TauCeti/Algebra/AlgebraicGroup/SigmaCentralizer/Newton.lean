/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.Representable
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Basic
import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.PointsAction
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.SlopeSpace.Basic
import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Centralizer
import TauCeti.LinearAlgebra.LinearMap.FixedPoints
import TauCeti.RingTheory.TensorProduct.AlgEquiv

/-!
# The twisted centralizer and the centralizer of the Newton morphism

Let `L / K` be an extension of fields, `σ` an endomorphism of `L` over `K` whose fixed elements lie
in `K`, `G = Spec H` an affine group over `K` and `b ∈ G(L)`. The twisted centralizer `J_b` is the
affine group over `K` with `J_b(A) = {g ∈ G(A ⊗[K] L) | g b = b σ(g)}`
(`TauCeti.CommHopfAlgCat.twistedCentralizer`), and `(J_b)_L` is a closed subgroup of `G_L`
(`TauCeti.CommHopfAlgCat.toBaseChangeTwistedCentralizer`). This file identifies the closed subgroup.

Fix `π ≠ 0` in `L` with `σ π = π`. Suppose that `L ⊗[K] H` is the direct sum of the slope spaces of
`b ∘ (σ ⊗ id)`, so that the Newton morphism `ν_b : D → G_L` is defined, and that `σ` has elements of
every period `n > 0`. Then `(J_b)_L` is the centralizer of `ν_b` in `G_L`. The group `G` is
arbitrary: it need not be of finite type or smooth. Apart from the slope decomposition nothing is
assumed about `b`. In particular it need not be decent.

One inclusion holds because `ν_b` comes from a central homomorphism `D → J_b`. For the other one,
let `Φ` be the `σ`-semilinear ring endomorphism of `L ⊗[K] H` given by `b ∘ (σ ⊗ id)` for the action
of `G` on its functions by conjugation. The functions of nonzero slope for `Φ` generate a `Φ`-stable
ideal `I`, and they vanish on the centralizer of `ν_b`. The quotient `C = (L ⊗[K] H) ⧸ I` is spanned
by functions of slope `0`, that is, by periodic vectors of `Φ`, and so by fixed vectors. Hence `C`
is the scalar extension of the `K`-algebra `C₀` of its fixed vectors, and the point `H → C` of `G`
comes from a point of `J_b` with values in `C₀`. So `(J_b)_L` contains the closed subscheme defined
by `I`, which contains the centralizer of `ν_b`.

## Main results

* `TauCeti.CommHopfAlgCat.exists_mapDomain_toBaseChangeTwistedCentralizer_eq`: let `C` be an
  `L`-algebra with a `σ`-semilinear endomorphism `φ` whose fixed vectors span it. Then a point
  `x ∈ G(C)` with `φ(x) = b⁻¹ x b` lies in the subgroup `(J_b)_L` of `G_L`.
* `TauCeti.CommHopfAlgCat.kerOfSurjective_toBaseChangeTwistedCentralizer`: over `L`, the twisted
  centralizer of `b` is the centralizer of `ν_b`, as a closed subgroup of `G_L`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §3.3.
* M. Rapoport, Th. Zink, *Period spaces for `p`-divisible groups*, Annals of Mathematics Studies 141
  (1996), Proposition 1.12 and Corollary 1.14, for decent points.
-/

public section

open CategoryTheory Function Multiplicative WithConv
open _root_.AlgHom (mapValue)
open Algebra.TensorProduct (includeRight productMap)
open scoped TensorProduct

namespace TauCeti

universe u

variable {K H L : Type u} [Field K] [CommRing H] [HopfAlgebra K H] [Field L] [Algebra K L]
  {σ : L →ₐ[K] L} (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap K L)) {b : WithConv (H →ₐ[K] L)}

namespace CommHopfAlgCat

/-- **Points of the twisted centralizer over `L`.** Let `C` be an `L`-algebra and `φ` an
endomorphism of `C` over `K` that restricts to `σ` on `L`, such that the elements of `C` fixed by
`φ` span it over `L`. Then every point `x ∈ G(C)` with `φ(x) = b⁻¹ x b` lies in the closed subgroup
`(J_b)_L` of `G_L`. -/
theorem exists_mapDomain_toBaseChangeTwistedCentralizer_eq
    {C : Type u} [CommRing C] [Algebra K C] [Algebra L C] [IsScalarTower K L C]
    (φ : C →ₐ[K] C) (hφ : ∀ a, φ (algebraMap L C a) = algebraMap L C (σ a))
    (hspan : Submodule.span L (Function.fixedPoints φ) = ⊤) {x : WithConv (H →ₐ[K] C)}
    (hx : mapValue φ x = (mapValue (IsScalarTower.toAlgHom K L C) b)⁻¹ * x *
      mapValue (IsScalarTower.toAlgHom K L C) b) :
    ∃ y : WithConv (L ⊗[K] twistedCentralizer hσ b →ₐ[L] C),
      BialgHom.mapDomain (toBaseChangeTwistedCentralizer hσ b).hom y =
        TauCeti.AlgHom.baseChangePointsMulEquiv (k := K) (K := L) x := by
  let F : C →ₛₗ[(σ : L →+* L)] C :=
    { toFun := φ
      map_add' := map_add φ
      map_smul' := fun a c ↦ by simp [Algebra.smul_def, hφ] }
  let C₀ : Subalgebra K C := AlgHom.equalizer φ (.id K C)
  have hC₀ : IsBaseChange L C₀.val.toLinearMap :=
    LinearMap.isBaseChange_subtype_of_coe_eq_fixedPoints (F := F)
      (W := Subalgebra.toSubmodule C₀) hσ hspan rfl
  let e : C₀ ⊗[K] L ≃ₐ[K] C :=
    (Algebra.TensorProduct.comm K C₀ L).trans (hC₀.algEquiv.restrictScalars K)
  let m : C₀ ⊗[K] L →ₐ[K] C := e
  have hm (c : C₀) (l : L) : m (c ⊗ₜ l) = l • (c : C) := hC₀.algEquiv_tmul l c
  have hmσ : m.comp (Algebra.TensorProduct.map (.id K C₀) σ) = φ.comp m := by
    ext c
    · simpa [hm] using c.property.symm
    · simp [hm, hφ, Algebra.smul_def]
  have hmL : m.comp includeRight = IsScalarTower.toAlgHom K L C := by
    ext l
    simp [hm, Algebra.smul_def]
  let g : WithConv (H →ₐ[K] C₀ ⊗[K] L) := e.mapValueMulEquiv.symm x
  have hmg : mapValue m g = x :=
    (AlgEquiv.mapValueMulEquiv_apply e g).symm.trans (e.mapValueMulEquiv.apply_symm_apply x)
  have hg : g ∈ AlgHom.twistedCentralizerBaseChange σ C₀ b := by
    refine (AlgHom.mem_twistedCentralizerBaseChange_iff _).2
      (AlgHom.mapValue_injective (φ := m) e.injective ?_)
    rw [map_mul, map_mul, hmg, AlgHom.mapValue_mapValue, AlgHom.mapValue_mapValue, hmσ,
      ← AlgHom.mapValue_mapValue (φ := m), hmg, hmL, hx, mul_assoc,
      mul_inv_cancel_left]
  let y₀ := (twistedCentralizerPointsMulEquiv hσ b C₀).symm ⟨g, hg⟩
  refine ⟨TauCeti.AlgHom.baseChangePointsMulEquiv (mapValue C₀.val y₀), ?_⟩
  rw [mapDomain_toBaseChangeTwistedCentralizer, MulEquiv.symm_apply_apply,
    ← mapValue_twistedCentralizerPointsMulEquiv, MulEquiv.apply_symm_apply,
    AlgHom.mapValue_mapValue]
  have hprod : (productMap (.id K C) (IsScalarTower.toAlgHom K L C)).comp
      (Algebra.TensorProduct.map C₀.val (.id K L)) = m := by
    ext <;> simp [hm, Algebra.smul_def]
  rw [hprod, hmg]

/-- The ideal of `L ⊗[K] H` generated by the functions of nonzero slope for the conjugation
action. -/
private noncomputable def slopeIdeal (σ : L →ₐ[K] L) (b : WithConv (H →ₐ[K] L)) (π : L) :
    Ideal (L ⊗[K] H) :=
  letI := (HopfAlgebra.conjugationComoduleAlgebra (R := K) (H := H)).toComodule
  Ideal.span (⋃ q ∈ ({0}ᶜ : Set ℚ), ((Comodule.semilinearEndOfPoint H σ b).slopeSpace π q : Set _))

/-- On points, the operator `b ∘ (σ ⊗ id)` for the conjugation action is `x ↦ b⁻¹ x b`, up to the
action of `σ` on scalars. -/
private theorem algHom_semilinearEndOfPoint_one_tmul {C : Type*} [CommRing C] [Algebra K C]
    [Algebra L C] [IsScalarTower K L C] (q : L ⊗[K] H →ₐ[L] C) (h : H) :
    (letI := (HopfAlgebra.conjugationComoduleAlgebra (R := K) (H := H)).toComodule
     q (Comodule.semilinearEndOfPoint H σ b (1 ⊗ₜ h))) =
      ((mapValue (IsScalarTower.toAlgHom K L C) b)⁻¹ *
        toConv ((q.restrictScalars K).comp includeRight) *
          mapValue (IsScalarTower.toAlgHom K L C) b).ofConv h := by
  let := HopfAlgebra.conjugationComoduleAlgebra (R := K) (H := H)
  have hq : q.restrictScalars K = productMap (IsScalarTower.toAlgHom K L C)
      ((q.restrictScalars K).comp includeRight) := by
    ext a
    · exact (q.commutes a).trans (by simp)
    · simp
  have key := HopfAlgebra.productMap_endOfPoint_conjugationComoduleAlgebra b
    (IsScalarTower.toAlgHom K L C) (toConv ((q.restrictScalars K).comp includeRight)) (1 ⊗ₜ h)
  rw [ofConv_toConv, ← hq] at key
  rw [Comodule.semilinearEndOfPoint_tmul, map_one]
  exact key.trans (by simp)

/-- The closed subgroup of `G_L` defined by `slopeIdeal σ b π` is contained in `(J_b)_L`. -/
private theorem mem_slopeIdeal_of_toBaseChangeTwistedCentralizer_eq_zero {π : L} (hσπ : σ π = π)
    (hper : ∀ n ≠ 0, ∃ x, minimalPeriod σ x = n)
    (h : ⨆ q, (Comodule.semilinearEndOfPoint H σ b).slopeSpace π q = ⊤) {z : L ⊗[K] H}
    (hz : (toBaseChangeTwistedCentralizer hσ b).hom z = 0) : z ∈ slopeIdeal σ b π := by
  let := HopfAlgebra.conjugationComoduleAlgebra (R := K) (H := H)
  let Φ : L ⊗[K] H →ₛₗ[(σ : L →+* L)] L ⊗[K] H := Comodule.semilinearEndOfPoint H σ b
  let I := slopeIdeal σ b π
  let q : L ⊗[K] H →ₐ[L] (L ⊗[K] H) ⧸ I := Ideal.Quotient.mkₐ L I
  have hV : ⨆ q, Φ.slopeSpace π q = ⊤ :=
    Comodule.iSup_slopeSpace_semilinearEndOfPoint_eq_top_of_regular (V := H) hσπ h
  have hI (r : ℚ) (hr : r ≠ 0) (v : L ⊗[K] H) (hv : v ∈ Φ.slopeSpace π r) : v ∈ I :=
    Ideal.subset_span (Set.mem_biUnion (Set.mem_compl_singleton_iff.2 hr) hv)
  -- `Φ` preserves `I`, so it acts on the quotient.
  let Φ' := ComoduleAlgebra.isRightComoduleAlgebra.semilinearEndOfPointAlgHom (B := H) σ b
  have hΦ' (v : L ⊗[K] H) : Φ' v = Φ v :=
    ComoduleAlgebra.isRightComoduleAlgebra.semilinearEndOfPointAlgHom_apply σ b v
  have hΦI : I ≤ I.comap Φ' := by
    refine Ideal.span_le.2 (Set.iUnion₂_subset fun r hr v hv ↦ Ideal.mem_comap.2 ?_)
    exact (hΦ' v).symm ▸ hI r hr _ (LinearMap.apply_mem_slopeSpace hσπ hv)
  let φ : (L ⊗[K] H) ⧸ I →ₐ[K] (L ⊗[K] H) ⧸ I := Ideal.quotientMapₐ I Φ' hΦI
  have hφ (v : L ⊗[K] H) : φ (q v) = q (Φ v) :=
    (Ideal.quotient_map_mkₐ I Φ' hΦI).trans (congrArg q (hΦ' v))
  -- The quotient is spanned by the images of the functions of slope `0`, and so by fixed vectors.
  have hspan : Submodule.span L (Function.fixedPoints φ) = ⊤ := by
    have hle : (⊤ : Submodule L (L ⊗[K] H)) ≤
        (Submodule.span L (Function.fixedPoints φ)).comap q.toLinearMap := by
      rw [← hV, iSup_le_iff]
      intro r
      rcases eq_or_ne r 0 with rfl | hr
      · exact (LinearMap.slopeSpace_zero_eq_span_fixedPoints (Φ := Φ) hper).le.trans <|
          Submodule.span_le.2 fun w hw ↦ Submodule.subset_span ((hφ w).trans (congrArg q hw))
      · intro v hv
        have : q v = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (hI r hr v hv)
        simp [this]
    refine top_unique fun c _ ↦ ?_
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mkₐ_surjective L I c
    exact hle Submodule.mem_top
  let x : WithConv (H →ₐ[K] (L ⊗[K] H) ⧸ I) := toConv ((q.restrictScalars K).comp includeRight)
  have hx : mapValue φ x = (mapValue (IsScalarTower.toAlgHom K L _) b)⁻¹ * x *
      mapValue (IsScalarTower.toAlgHom K L _) b := by
    refine WithConv.ext (AlgHom.ext fun h ↦ ?_)
    rw [AlgHom.mapValue_apply]
    exact (hφ _).trans (algHom_semilinearEndOfPoint_one_tmul q h)
  obtain ⟨y, hy⟩ := exists_mapDomain_toBaseChangeTwistedCentralizer_eq hσ (b := b) φ
    (fun a ↦ (hφ (algebraMap L _ a)).trans (congrArg q
      (ComoduleAlgebra.isRightComoduleAlgebra.semilinearEndOfPoint_algebraMap σ b a))) hspan hx
  have hyq : BialgHom.mapDomain (toBaseChangeTwistedCentralizer hσ b).hom y = toConv q := by
    rw [hy]
    refine (AlgHom.baseChangePointsMulEquiv (k := K) (K := L)).symm.injective ?_
    rw [MulEquiv.symm_apply_apply]
    exact WithConv.ext <| AlgHom.ext fun h ↦
      (AlgHom.baseChangePointsMulEquiv_symm_apply (K := L) (toConv q) h).symm
  refine Ideal.Quotient.eq_zero_iff_mem.1 (Eq.trans ?_ (map_zero y.ofConv))
  rw [← hz, ← BialgHom.mapDomain_apply_apply, hyq, ofConv_toConv, Ideal.Quotient.mkₐ_eq_mk]

variable {π : L} (hπ : π ≠ 0) (hσπ : σ π = π)
  (h : DirectSum.IsInternal ((Comodule.semilinearEndOfPoint H σ b).slopeSpace π))

/-- Let `v` be a function of slope `r` for the conjugation action. If a point `y` of `G_L` commutes
with the value of `ν_b` at `t`, then `v(y) = t([r]) v(y)`. -/
private theorem eq_mul_of_commute_newtonHom {B : Type*} [CommRing B] [Algebra L B]
    {y : WithConv (L ⊗[K] H →ₐ[L] B)} {t : WithConv (SlopeProtorus.CoordinateRing L →ₐ[L] B)}
    (hy : Commute y (BialgHom.mapDomain (SlopeProtorus.newtonHom hπ hσπ h) t)) {r : ℚ}
    {v : L ⊗[K] H}
    (hv : letI := (HopfAlgebra.conjugationComoduleAlgebra (R := K) (H := H)).toComodule
      v ∈ (Comodule.semilinearEndOfPoint H σ b).slopeSpace π r) :
    y.ofConv v = t.ofConv (MonoidAlgebra.single (ofAdd r) 1) * y.ofConv v := by
  let := (HopfAlgebra.conjugationComoduleAlgebra (R := K) (H := H)).toComodule
  let : Algebra K B := Algebra.compHom B (algebraMap K L)
  have : IsScalarTower K L B := .of_algebraMap_eq' rfl
  let ν := SlopeProtorus.newtonHom hπ hσπ h
  let φ := IsScalarTower.toAlgHom K L B
  let z : WithConv (SlopeProtorus.CoordinateRing K →ₐ[K] B) :=
    (DiagonalizableGroup.pointsMulEquiv (R := K)).symm
      (DiagonalizableGroup.pointsMulEquiv (R := L) t)
  let p := DiagonalizableGroup.pointsHomOfBaseChange ν φ z
  let x := (AlgHom.baseChangePointsMulEquiv (k := K) (K := L)).symm y
  have hp : p = (AlgHom.baseChangePointsMulEquiv (K := L)).symm (BialgHom.mapDomain ν t) := by
    refine (DiagonalizableGroup.pointsHomOfBaseChange_toAlgHom ν z).trans ?_
    rw [MulEquiv.apply_symm_apply, MulEquiv.symm_apply_apply]
  have hcomm : p⁻¹ * x * p = x := by
    rw [mul_assoc, hp, (hy.map (AlgHom.baseChangePointsMulEquiv (k := K) (K := L)).symm).eq,
      inv_mul_cancel_left]
  -- Evaluation at `x` of the image of `v` in `B ⊗[K] H` is evaluation of `v` at `y`.
  have hval (v : L ⊗[K] H) : productMap (.id K B) x.ofConv (φ.toLinearMap.rTensor H v) =
      y.ofConv v := by
    induction v with
    | add v w hv hw => simp only [map_add, hv, hw]
    | tmul l a =>
      have hl := map_smul y.ofConv l (1 ⊗ₜ a)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at hl
      simp [hl, x, φ, Algebra.smul_def]
  have key := HopfAlgebra.productMap_endOfPoint_conjugationComoduleAlgebra p (.id K B) x
    (φ.toLinearMap.rTensor H v)
  rw [AlgHom.mapValue_id, MonoidHom.id_apply, hcomm, hval,
    DiagonalizableGroup.endOfPoint_pointsHomOfBaseChange_rTensor ν φ z
      (SlopeProtorus.slopeSpace_le_weightSpace_newtonHom H hπ hσπ h r hv)] at key
  rw [Algebra.smul_def, map_mul, hval] at key
  refine key.symm.trans ?_
  simp [z]

/-- Functions of nonzero slope for the conjugation action vanish on the centralizer of `ν_b`. -/
private theorem slopeIdeal_le_centralizerHopfIdeal :
    slopeIdeal σ b π ≤
      (BialgHom.centralizerHopfIdeal (SlopeProtorus.newtonHom hπ hσπ h)).toIdeal := by
  let I := (BialgHom.centralizerHopfIdeal (SlopeProtorus.newtonHom hπ hσπ h)).toIdeal
  let q : L ⊗[K] H →ₐ[L] (L ⊗[K] H) ⧸ I := Ideal.Quotient.mkₐ L I
  refine Ideal.span_le.2 (Set.iUnion₂_subset fun r hr v hv ↦ Ideal.Quotient.eq_zero_iff_mem.1 ?_)
  have hcomm := BialgHom.commute_mapValue_mapDomain_of_centralizerHopfIdeal_le_ker
    (SlopeProtorus.newtonHom hπ hσπ h) (g := toConv q) (Ideal.mk_ker (I := I)).ge
    (Algebra.TensorProduct.includeLeft : _ →ₐ[L] _ ⊗[L] SlopeProtorus.CoordinateRing L)
    (toConv includeRight)
  have key : q v ⊗ₜ[L] (1 : SlopeProtorus.CoordinateRing L) =
      q v ⊗ₜ[L] MonoidAlgebra.single (ofAdd r) 1 := by
    simpa [AlgHom.mapValue_apply] using eq_mul_of_commute_newtonHom hπ hσπ h hcomm hv
  -- Compare the coefficients of `[r]`.
  let f : SlopeProtorus.CoordinateRing L →ₗ[L] L :=
    FunLike.evalLinearMap L (Multiplicative ℚ →₀ L) (ofAdd r) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv L).toLinearMap
  have hr' : (1 : Multiplicative ℚ) ≠ ofAdd r := fun h ↦ hr (ofAdd_eq_one.1 h.symm)
  have hv0 : q v = 0 := by
    simpa [f, MonoidAlgebra.one_def, hr'] using
      (congrArg (fun z ↦ TensorProduct.rid L _ (f.lTensor _ z)) key).symm
  rwa [Ideal.Quotient.mkₐ_eq_mk] at hv0

variable (b) in
/-- **The twisted centralizer over `L` is the centralizer of the Newton morphism**, as a closed
subgroup of `G_L`. Let `σ` fix `π ≠ 0`, let `L ⊗[K] H` be the direct sum of the slope spaces of
`b ∘ (σ ⊗ id)`, and let `σ` have an element of every minimal period `n > 0`.

The assumption on periods cannot be dropped. Let `L = K`, `σ = id`, let `π` not be a root of unity,
and let `b ∈ G(K)` have finite order. Then every function has slope `0`, so `ν_b` is trivial and its
centralizer is `G`, but `J_b` is the centralizer of `b`. -/
theorem kerOfSurjective_toBaseChangeTwistedCentralizer
    (hper : ∀ n ≠ 0, ∃ x, minimalPeriod σ x = n) :
    HopfIdeal.kerOfSurjective (toBaseChangeTwistedCentralizer hσ b).hom
        (toBaseChangeTwistedCentralizer_surjective hσ b) =
      BialgHom.centralizerHopfIdeal (R := L) (H := L ⊗[K] H)
        (SlopeProtorus.newtonHom hπ hσπ h) := by
  refine le_antisymm (HopfIdeal.toIdeal_le_toIdeal.1 fun z hz ↦
    slopeIdeal_le_centralizerHopfIdeal hπ hσπ h <|
      mem_slopeIdeal_of_toBaseChangeTwistedCentralizer_eq_zero hσ hσπ hper h.submodule_iSup_eq_top
        ((HopfIdeal.mem_kerOfSurjective _ _).1 hz)) (HopfIdeal.toIdeal_le_toIdeal.1 ?_)
  rw [HopfIdeal.kerOfSurjective_toIdeal]
  refine (BialgHom.centralizerHopfIdeal_le_ker_iff _
    (toConv (toBaseChangeTwistedCentralizer hσ b).hom.toAlgHom)).2 fun B _ _ φ t ↦ ?_
  let : Algebra K B := Algebra.compHom B (algebraMap K L)
  have : IsScalarTower K L B := .of_algebraMap_eq' rfl
  -- Both sides are images of points of `J_b` with values in `B`, and the second one is central.
  let z := (DiagonalizableGroup.pointsMulEquiv (R := K)).symm
    (DiagonalizableGroup.pointsMulEquiv (R := L) t)
  let g := twistedCentralizerPointsMulEquiv hσ b B
    ((AlgHom.baseChangePointsMulEquiv (k := K)).symm (toConv φ))
  have hc : Commute (g : WithConv (H →ₐ[K] B ⊗[K] L))
      (SlopeProtorus.newtonCentralizerHom B hπ hσπ h z) :=
    congrArg Subtype.val (Subgroup.mem_center_iff.1
      (SlopeProtorus.newtonCentralizerHom_mem_center hπ hσπ h z) g)
  have key := (hc.map (mapValue (productMap (.id K B) (IsScalarTower.toAlgHom K L B)))).map
    (AlgHom.baseChangePointsMulEquiv (k := K) (K := L))
  rw [SlopeProtorus.mapValue_productMap_newtonCentralizerHom, MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply, MulEquiv.symm_apply_apply,
    ← mapDomain_toBaseChangeTwistedCentralizer, BialgHom.mapDomain_apply] at key
  rwa [AlgHom.mapValue_apply]

end CommHopfAlgCat

end TauCeti
