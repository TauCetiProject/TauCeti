/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.ChangeOfRepresentative
public import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.Representable
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality

/-!
# The descent datum of the twisted centralizer

Let `L / K` be an extension of fields, `σ` an automorphism of `L` over `K` whose fixed elements lie
in `K`, `G = Spec H` an affine group over `K` and `b ∈ G(L)`. The twisted centralizer `J_b`
(`TauCeti.CommHopfAlgCat.twistedCentralizer`) is an affine group over `K` with a closed embedding
`i : (J_b)_L → G_L` over `L`. The embedding is not defined over `K` in general. This file shows that

`Ad(b) ∘ σ(i) = i`,

for the conjugate `σ(i)` of `i` by `σ`: the subgroup `(J_b)_L` of `G_L` is given with the descent
datum `Ad(b) ∘ σ`. If `i` is an isomorphism with inverse `ψ`, then `σ(ψ) = ψ ∘ Ad(b)`. In this case
`J_b` is the inner twist of `G` by `b`, in the form in which inner twists enter
`AlgHom.TwistedConjClasses.innerTwistEquiv`.

## Main results

* `TauCeti.CommHopfAlgCat.conjIso_hom_comp_scalarConj_toBaseChangeTwistedCentralizer`:
  `Ad(b) ∘ σ(i) = i`.
* `TauCeti.CommHopfAlgCat.scalarConj_hom_of_inv_eq_toBaseChangeTwistedCentralizer`:
  `σ(ψ) = ψ ∘ Ad(b)`, if `i` has the inverse `ψ`.
* `TauCeti.CommHopfAlgCat.equiv_symm_mapOver_toBaseChangeTwistedCentralizer`: the homomorphism
  `J_b(L) → G(L)` given by `i`. Here `σ` need not be bijective.
* `TauCeti.CommHopfAlgCat.toBaseChangeTwistedCentralizer_comp_baseChangeMap_isoOfTwistedConj_hom`:
  for `c = g b σ(g)⁻¹`, the isomorphism `J_b ≅ J_c` is the restriction of `Ad(g)` over `L`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §5.2.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §3.3.
-/

public section

open CategoryTheory WithConv
open TauCeti.GaloisPoints hiding mapValue
open _root_.AlgHom (mapValue)
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u

variable {K H L : Type u} [Field K] [CommRing H] [HopfAlgebra K H] [Field L] [Algebra K L]

/-- On points over `L`, the embedding `(J_b)_L → G_L` sends `c ∈ J_b(L) ⊆ G(L ⊗[K] L)` to its image
in `G(L)` under the multiplication `L ⊗[K] L → L`. -/
theorem equiv_symm_mapOver_toBaseChangeTwistedCentralizer
    {σ : L →ₐ[K] L} (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap K L))
    (b : WithConv (H →ₐ[K] L)) (c : WithConv (twistedCentralizer hσ b →ₐ[K] L)) :
    (equiv K (_root_.CommHopfAlgCat.of K H) L).symm (mapOver (toBaseChangeTwistedCentralizer hσ b)
        (equiv K (twistedCentralizer hσ b) L c)) =
      mapValue (Algebra.TensorProduct.lmul' K) (twistedCentralizerPointsMulEquiv hσ b L c) := by
  have hm : Algebra.TensorProduct.productMap (.id K L) (IsScalarTower.toAlgHom K L L) =
      Algebra.TensorProduct.lmul' K := by
    ext <;> simp
  refine (AlgHom.baseChangePointsMulEquiv (k := K) (K := L)).injective ?_
  have h := baseChangeEquiv_mapOver (toBaseChangeTwistedCentralizer hσ b)
    (equiv K (twistedCentralizer hσ b) L c)
  rw [baseChangeEquiv_apply, baseChangeEquiv_apply, MulEquiv.symm_apply_apply] at h
  refine h.trans ((mapDomain_toBaseChangeTwistedCentralizer hσ b _).trans ?_)
  rw [MulEquiv.symm_apply_apply, hm]

/-- **Over `L`, the change of representative is conjugation by `g`.** Let `c = g b σ(g)⁻¹`. The
composite of the isomorphism `J_b ≅ J_c` over `L` with the embedding `(J_c)_L → G_L` is the
composite of the embedding `(J_b)_L → G_L` with the inner automorphism `Ad(g)` of `G_L`. The
statement is in coordinates, which reverses the order of composition. -/
@[reassoc]
theorem toBaseChangeTwistedCentralizer_comp_baseChangeMap_isoOfTwistedConj_hom
    {σ : L →ₐ[K] L} (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap K L))
    {b c : WithConv (H →ₐ[K] L)} (g : WithConv (H →ₐ[K] L)) (h : g * b * (mapValue σ g)⁻¹ = c) :
    toBaseChangeTwistedCentralizer hσ c ≫ baseChangeMap (K := L)
        ((twistedCentralizerPointsIso hσ b).isoOfTwistedConj
          (twistedCentralizerPointsIso hσ c) g h).hom =
      (conjIso (equiv K (_root_.CommHopfAlgCat.of K H) L g)).hom ≫
        toBaseChangeTwistedCentralizer hσ b := by
  refine hom_ext_of_apply_points (P := fun A ↦ WithConv (L ⊗[K] H →ₐ[L] A)) (fun _ x ↦ x)
    (fun _ ↦ Function.injective_id) fun A x ↦ ?_
  let _ : Algebra K A := Algebra.compHom A (algebraMap K L)
  have : IsScalarTower K L A := .of_algebraMap_eq' rfl
  obtain ⟨y, rfl⟩ := (AlgHom.baseChangePointsMulEquiv (k := K) (K := L)).surjective x
  have hr : (Algebra.TensorProduct.productMap (.id K A) (IsScalarTower.toAlgHom K L A)).comp
      Algebra.TensorProduct.includeRight = (Algebra.ofId L A).restrictScalars K := by
    ext
    simp [Algebra.ofId_apply]
  -- The effect of `Ad(g)` on the points of `G_L`.
  have hconj (z : WithConv (H →ₐ[K] A)) :
      BialgHom.mapDomain (conjIso (equiv K (_root_.CommHopfAlgCat.of K H) L g)).hom.hom
          (AlgHom.baseChangePointsMulEquiv (k := K) (K := L) z) =
        AlgHom.baseChangePointsMulEquiv (k := K) (K := L)
          (mapValue ((Algebra.ofId L A).restrictScalars K) g * z *
            (mapValue ((Algebra.ofId L A).restrictScalars K) g)⁻¹) := by
    rw [conjIso_def, _root_.CommHopfAlgCat.innerConjugationIso_hom_hom, baseChangeEquiv_apply,
      MulEquiv.symm_apply_apply, HopfAlgebra.mapDomain_pointConjugationBialgEquiv,
      AlgHom.mapValue_baseChangePointsMulEquiv]
    simp only [map_mul, map_inv]
  have hy := (twistedCentralizerPointsIso hσ b).coe_hom_app_mapDomain_isoOfTwistedConj_hom
    (twistedCentralizerPointsIso hσ c) g h (.of K A) y
  rw [twistedCentralizerPointsIso_hom_app_apply, twistedCentralizerPointsIso_hom_app_apply] at hy
  simp only [← BialgHom.mapDomain_apply, _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply]
  rw [mapDomain_toBaseChangeTwistedCentralizer, mapDomain_toBaseChangeTwistedCentralizer]
  simp only [hom_baseChangeMap, BialgHom.baseChangePointsMulEquiv_symm_mapDomain,
    MulEquiv.symm_apply_apply, hy, hconj]
  simp only [map_mul, map_inv, AlgHom.mapValue_mapValue, hr]

section Automorphism

variable {σ : L ≃ₐ[K] L}
  (hσ : ∀ x, (σ : L →ₐ[K] L) x = x → x ∈ Set.range (algebraMap K L)) (b : WithConv (H →ₐ[K] L))

/-- **The descent datum of the twisted centralizer.** The closed embedding `i : (J_b)_L → G_L`
satisfies `Ad(b) ∘ σ(i) = i`. The statement is in coordinates, which reverses the order of
composition. -/
theorem conjIso_hom_comp_scalarConj_toBaseChangeTwistedCentralizer :
    (conjIso (equiv K (_root_.CommHopfAlgCat.of K H) L b)).hom ≫ _root_.CommHopfAlgCat.ofHom
        ((toBaseChangeTwistedCentralizer hσ b).hom.scalarConj σ) =
      toBaseChangeTwistedCentralizer hσ b := by
  let J := twistedCentralizer hσ b
  let T := toBaseChangeTwistedCentralizer hσ b
  let c : J ⊗[K] L →ₐ[K] L ⊗[K] J := (Algebra.TensorProduct.comm K J L).toAlgHom
  let u := twistedCentralizerPoint hσ b
  let ε := AlgHom.baseChangePointsMulEquiv (k := K) (K := L) (A := H) (R := L ⊗[K] J)
  have hT (h : H) : T.hom (1 ⊗ₜ h) = c (u.ofConv h) :=
    (toBaseChangeTwistedCentralizer_tmul hσ b 1 h).trans (one_smul _ _)
  -- On the universal point, scalar conjugation is the action of `σ` on the coefficients.
  have hc (z : J ⊗[K] L) : σ • c z = c (Algebra.TensorProduct.map (.id K J) (σ : L →ₐ[K] L) z) :=
    (ScalarAut.algebraTensorProductMap_eq_smul σ (c z)).symm.trans
      (Algebra.TensorProduct.comm_comp_map_apply (.id K J) (σ : L →ₐ[K] L) z).symm
  have h1 : toConv T.hom.toAlgHom = ε (mapValue c u) := by
    refine ε.symm.injective (WithConv.ext (AlgHom.ext fun h ↦ ?_))
    rw [MulEquiv.symm_apply_apply, AlgHom.mapValue_apply]
    exact (AlgHom.baseChangePointsMulEquiv_symm_apply _ h).trans (hT h)
  have h2 : toConv (T.hom.scalarConj σ).toAlgHom =
      ε (mapValue c (mapValue (Algebra.TensorProduct.map (.id K J) (σ : L →ₐ[K] L)) u)) := by
    refine ε.symm.injective (WithConv.ext (AlgHom.ext fun h ↦ ?_))
    rw [MulEquiv.symm_apply_apply, AlgHom.mapValue_apply, AlgHom.mapValue_apply]
    refine (AlgHom.baseChangePointsMulEquiv_symm_apply _ h).trans ?_
    exact (BialgHom.scalarConj_one_tmul σ T.hom h).trans ((congrArg _ (hT h)).trans (hc _))
  have h3 : mapValue (Algebra.ofId L (L ⊗[K] J))
      (AlgHom.baseChangePointsMulEquiv (k := K) (K := L) b) =
        ε (mapValue c (mapValue Algebra.TensorProduct.includeRight b)) := by
    have hcr : c.comp Algebra.TensorProduct.includeRight =
        (Algebra.ofId L (L ⊗[K] J)).restrictScalars K :=
      (Algebra.TensorProduct.comm_comp_includeRight K J L).trans
        (by ext; simp [Algebra.ofId_apply])
    rw [AlgHom.mapValue_baseChangePointsMulEquiv, AlgHom.mapValue_mapValue, hcr]
  have hu := (AlgHom.mem_twistedCentralizerBaseChange_iff _).1 (twistedCentralizerPoint_mem hσ b)
  have key : toConv T.hom.toAlgHom = mapValue (Algebra.ofId L (L ⊗[K] J))
      (AlgHom.baseChangePointsMulEquiv (k := K) (K := L) b) *
        toConv (T.hom.scalarConj σ).toAlgHom * (mapValue (Algebra.ofId L (L ⊗[K] J))
          (AlgHom.baseChangePointsMulEquiv (k := K) (K := L) b))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, h1, h2, h3]
    simpa only [map_mul] using congrArg (fun g ↦ ε (mapValue c g)) hu
  refine _root_.CommHopfAlgCat.hom_ext <| BialgHom.coe_toAlgHom_injective <|
    WithConv.toConv_injective ?_
  rw [_root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_ofHom, conjIso_def,
    _root_.CommHopfAlgCat.innerConjugationIso_hom_hom, baseChangeEquiv_apply,
    MulEquiv.symm_apply_apply]
  exact (HopfAlgebra.toConv_comp_pointConjugationBialgEquiv ..).trans key.symm

variable {hσ b} in
/-- **If `(J_b)_L → G_L` is an isomorphism, then `J_b` is the inner twist of `G` by `b`**: the
inverse `ψ : G_L ≅ (J_b)_L` satisfies `σ(ψ) = ψ ∘ Ad(b)`. Here `ψ` is given by its coordinate map
`e`, in the opposite direction. -/
theorem scalarConj_hom_of_inv_eq_toBaseChangeTwistedCentralizer
    {e : baseChange (K := L) (twistedCentralizer hσ b) ≅
      baseChange (K := L) (_root_.CommHopfAlgCat.of K H)}
    (he : e.inv = toBaseChangeTwistedCentralizer hσ b) :
    e.hom.hom.scalarConj σ =
      (e.hom ≫ (conjIso (equiv K (_root_.CommHopfAlgCat.of K H) L b)).hom).hom := by
  rw [scalarConj_hom_eq_iff, he]
  exact conjIso_hom_comp_scalarConj_toBaseChangeTwistedCentralizer hσ b

end Automorphism

end TauCeti.CommHopfAlgCat
