/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Analysis.Matrix.Cartan.Closed.Basic
public import TauCeti.Analysis.Matrix.Cartan.Realify
import TauCeti.Analysis.Calculus.ContDiff.Star
import TauCeti.Analysis.Matrix.GeneralLinearGroup.Connected
import TauCeti.Analysis.Matrix.SymplecticGroup.Connected
import TauCeti.Geometry.Manifold.ContMDiff.Submodule
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Topology.Algebra.SymplecticGroup

/-!
# Smooth Cartan decompositions of the real symplectic group and of the realified `GL(n, ℂ)`

Let `G` be a closed subgroup of `GL(2n, ℝ) = GL (n ⊕ n) ℝ`, stable under transposition, with
finitely many connected components, whose orthogonal part `G ∩ O(2n)` is the realified unitary
group `U(n)`. The generic Cartan decomposition of a closed matrix group
(`Subgroup.cartanHomeomorphOfIsClosed`) writes every `g ∈ G` uniquely as `k * exp X` with
`k ∈ G ∩ O(2n)` and `X` in the symmetric part `𝔭_G` of the Lie algebra of `G`
(`Subgroup.hermitianLieSubmodule`). Reading `k` as `realify U` for a unitary `U`, this file proves
that

`U(n) × 𝔭_G → G`,  `(U, X) ↦ realify U * exp X`,

is a **diffeomorphism** (`Subgroup.realifyUnitaryCartanDiffeomorph`), for the native Lie group
structure of `U(n)` (`Unitary.instChartedSpace`), the vector space structure of `𝔭_G` and any
manifold structure on `G` whose inclusion into `GL (n ⊕ n) ℝ` is a smooth embedding, such as the
closed-subgroup charts. The unitary factor of `g` realifies to the orthogonal polar factor of `g`,
and the symmetric factor is the logarithm `log √(gᵀ g)` of its positive polar factor.

Both directions are read off the smooth Cartan decomposition
`Matrix.GeneralLinearGroup.cartanDiffeomorph` of `GL(2n, ℝ)`. Realification is a real linear map
of matrices, so it is smooth from `U(n)` to `O(2n)`. In the other direction, the unitary factor
is the image of the orthogonal polar factor under a linear left inverse of realification.

Two subgroups satisfy these hypotheses: the real symplectic group `Sp(2n, ℝ)`
(`TauCeti.GLSymplectic.cartanDiffeomorph`) and the realification `C_ℝ` of `GL(n, ℂ)`, the
invertible real matrices commuting with `J` (`Matrix.GeneralLinearGroup.realifyCartanDiffeomorph`).
Both are closed, stable under transposition and path connected, and in both cases `G ∩ O(2n)` is
the realified `U(n)` (`TauCeti.GLSymplectic.inf_unitarySubgroup`,
`Matrix.GeneralLinearGroup.unitarySubgroup_inf_range_realify`). Their symmetric Lie algebra parts
are the symmetric matrices in `𝔰𝔭(2n, ℝ)` (`TauCeti.GLSymplectic.mem_hermitianLieSubmodule_iff`)
and the symmetric matrices commuting with `J`
(`Matrix.GeneralLinearGroup.mem_hermitianLieSubmodule_range_realify_iff`). These diffeomorphisms
are given by the same formula as the Cartan homeomorphisms `TauCeti.GLSymplectic.cartanHomeomorph`
and `Matrix.GeneralLinearGroup.realifyCartanHomeomorph`, whose symmetric factor is a subtype of the
symmetric matrices rather than a vector subspace. For `Sp(2n, ℝ)` the unitary factor is the direct
polar factor `TauCeti.GLSymplectic.polarUnitary`
(`TauCeti.GLSymplectic.unitaryGroupEquivSymplecticInfOrthogonal_cartanDiffeomorph_symm_apply_fst`).

As for `Matrix.GeneralLinearGroup.cartanDiffeomorph`, the matrices carry the `ℓ²` operator norm:
to use these declarations, open the `Matrix.Norms.L2Operator` scope and enable
`Matrix.l2OpNormedAlgebraReal` as a local instance.

## Main definitions

* `Subgroup.realifyUnitaryCartanDiffeomorph`: the diffeomorphism `U(n) × 𝔭_G ≃ₘ G`,
  `(U, X) ↦ realify U * exp X`, for a closed transpose-stable `G ≤ GL(2n, ℝ)` with finitely many
  components whose orthogonal part is the realified `U(n)`.
* `TauCeti.GLSymplectic.cartanDiffeomorph`: the smooth Cartan decomposition of `Sp(2n, ℝ)`.
* `Matrix.GeneralLinearGroup.realifyCartanDiffeomorph`: the smooth Cartan decomposition of the
  realified `GL(n, ℂ)`.

## Main results

* `TauCeti.GLSymplectic.mem_hermitianLieSubmodule_iff`: the symmetric part of the Lie algebra of
  `Sp(2n, ℝ)` consists of the symmetric matrices in `𝔰𝔭(2n, ℝ)`.
* `Matrix.GeneralLinearGroup.mem_hermitianLieSubmodule_range_realify_iff`: the symmetric part of
  the Lie algebra of the realified `GL(n, ℂ)` consists of the symmetric matrices commuting with `J`.
* `Subgroup.val_realifyUnitaryCartanDiffeomorph_apply`,
  `Subgroup.realify_realifyUnitaryCartanDiffeomorph_symm_apply_fst`,
  `Subgroup.coe_realifyUnitaryCartanDiffeomorph_symm_apply_snd`, and their specializations: the
  diffeomorphisms send `(U, X)` to `realify U * exp X`, and their inverses send `g` to the unitary
  matrix realifying to the orthogonal polar factor of `g` and to `log √(gᵀ g)`.

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter I, Section 17 and Chapter VI, Section 2.
* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  Graduate Texts in Mathematics 27, Oxford University Press, 2017, Section 2.2.
-/

public section

noncomputable section

open TauCeti Matrix Matrix.GeneralLinearGroup Manifold

open scoped ContDiff Manifold MatrixOrder Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

namespace Subgroup

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (GL (n ⊕ n) ℝ)}

variable (hG : G ⊓ unitarySubgroup (GL (n ⊕ n) ℝ) = (unitarySubgroup (GL n ℂ)).map (realify n ℂ))
  (hH : IsClosed (G : Set (GL (n ⊕ n) ℝ))) (hstar : ∀ g ∈ G, star g ∈ G)
  (hfin : Finite (ConnectedComponents G))

/-- The Cartan decomposition `(U, X) ↦ realify U * exp X` of `G`, as a homeomorphism: the generic
Cartan decomposition of `G`, with its orthogonal factor identified with `U(n)` by realification. -/
private def realifyUnitaryCartanHomeomorph : unitaryGroup n ℂ × G.hermitianLieSubmodule ≃ₜ G :=
  (((realifyUnitaryHomeomorph hG).trans
      { toFun u := ⟨u.val, mem_unitaryPart.2 u.property⟩
        invFun k := ⟨k.val, mem_unitaryPart.1 k.property⟩
        left_inv _ := rfl
        right_inv _ := rfl
        continuous_toFun := continuous_subtypeVal.subtype_mk _
        continuous_invFun := continuous_subtypeVal.subtype_mk _ }).prodCongr
    (Homeomorph.refl _)).trans (G.cartanHomeomorphOfIsClosed hH hstar hfin)

private theorem val_realifyUnitaryCartanHomeomorph_apply
    (p : unitaryGroup n ℂ × G.hermitianLieSubmodule) :
    ((realifyUnitaryCartanHomeomorph hG hH hstar hfin p : GL (n ⊕ n) ℝ) :
        Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      (p.1 : Matrix n n ℂ).realify * NormedSpace.exp (p.2 : Matrix (n ⊕ n) (n ⊕ n) ℝ) := by
  simp [realifyUnitaryCartanHomeomorph]

private theorem realify_realifyUnitaryCartanHomeomorph_symm_apply_fst (g : G) :
    ((((realifyUnitaryCartanHomeomorph hG hH hstar hfin).symm g).1 : unitaryGroup n ℂ) :
        Matrix n n ℂ).realify =
      ((g : GL (n ⊕ n) ℝ).polarUnitary : Matrix (n ⊕ n) (n ⊕ n) ℝ) := by
  simp [realifyUnitaryCartanHomeomorph]

private theorem coe_realifyUnitaryCartanHomeomorph_symm_apply_snd (g : G) :
    (((realifyUnitaryCartanHomeomorph hG hH hstar hfin).symm g).2 :
        Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      cfc Real.log (CFC.sqrt (star ((g : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) *
        ((g : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ))) := by
  simp [realifyUnitaryCartanHomeomorph]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
  (hGe : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Matrix (n ⊕ n) (n ⊕ n) ℝ) ∞
    (Subtype.val : G → GL (n ⊕ n) ℝ))

include hGe in
/-- The Cartan decomposition map of `G` is smooth. -/
private theorem contMDiff_realifyUnitaryCartanHomeomorph :
    ContMDiff ((Unitary.model (Matrix n n ℂ)).prod 𝓘(ℝ, G.hermitianLieSubmodule)) 𝓘(ℝ, E) ∞
      (realifyUnitaryCartanHomeomorph hG hH hstar hfin) := by
  -- Read in `GL (n ⊕ n) ℝ`, the map is the Cartan diffeomorphism of `GL (n ⊕ n) ℝ` composed with
  -- realification on the unitary factor and the inclusion of `𝔭_G` into the symmetric matrices.
  refine hGe.contMDiff_iff_comp.2 ?_
  let ι : G.hermitianLieSubmodule →ₗ[ℝ] selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) ℝ) :=
    { toFun X := ⟨X, (mem_hermitianLieSubmodule.1 X.property).1⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  -- Realification is a real linear map of matrices, so it is smooth from `U(n)` to `O(2n)`.
  have hU : ContMDiff (Unitary.model (Matrix n n ℂ)) (Unitary.model (Matrix (n ⊕ n) (n ⊕ n) ℝ))
      ∞ (fun U ↦ (realifyUnitaryHomeomorph hG U : unitaryGroup (n ⊕ n) ℝ)) :=
    Unitary.contMDiff_iff.2 <|
      ((realifyLinearMap n n ℂ).toContinuousLinearMap.contDiff.comp_contMDiff
        Unitary.contMDiff_val).congr fun _ ↦ by simp
  have h := (cartanDiffeomorph (n ⊕ n) ℝ).contMDiff.comp
    ((hU.comp contMDiff_fst).prodMk
      (ι.toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_snd))
  refine h.congr fun p ↦ Units.ext ?_
  simp [ι, val_realifyUnitaryCartanHomeomorph_apply]

include hGe in
/-- The inverse of the Cartan decomposition map of `G` is smooth. -/
private theorem contMDiff_realifyUnitaryCartanHomeomorph_symm :
    ContMDiff 𝓘(ℝ, E) ((Unitary.model (Matrix n n ℂ)).prod 𝓘(ℝ, G.hermitianLieSubmodule)) ∞
      (realifyUnitaryCartanHomeomorph hG hH hstar hfin).symm := by
  have hsymm := (cartanDiffeomorph (n ⊕ n) ℝ).symm.contMDiff.comp hGe.contMDiff
  refine ContMDiff.prodMk ?_ ?_
  · -- The unitary factor is a linear left inverse of realification applied to the orthogonal
    -- polar factor.
    obtain ⟨L, hL⟩ := (realifyLinearMap n n ℂ).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 fun _ _ h ↦ Matrix.realify_injective (by simpa using h))
    refine Unitary.contMDiff_iff.2 ((L.toContinuousLinearMap.contDiff.comp_contMDiff
      (Unitary.contMDiff_val.comp (contMDiff_fst.comp hsymm))).congr fun g ↦ ?_)
    have hL' := LinearMap.congr_fun hL
      (((realifyUnitaryCartanHomeomorph hG hH hstar hfin).symm g).1 : Matrix n n ℂ)
    simp only [LinearMap.comp_apply, realifyLinearMap_apply, LinearMap.id_apply,
      realify_realifyUnitaryCartanHomeomorph_symm_apply_fst] at hL'
    simp only [Function.comp_apply, cartanDiffeomorph_symm_apply_fst,
      LinearMap.coe_toContinuousLinearMap']
    exact hL'.symm
  · -- The symmetric factor is the one of `GL (n ⊕ n) ℝ`, which lies in the subspace `𝔭_G`.
    have hsnd (g : G) :
        ((((cartanDiffeomorph (n ⊕ n) ℝ).symm g).2 : selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) ℝ)) :
          Matrix (n ⊕ n) (n ⊕ n) ℝ) =
          (((realifyUnitaryCartanHomeomorph hG hH hstar hfin).symm g).2 :
            Matrix (n ⊕ n) (n ⊕ n) ℝ) :=
      (coe_cartanDiffeomorph_symm_apply_snd _).trans
        (coe_realifyUnitaryCartanHomeomorph_symm_apply_snd hG hH hstar hfin g).symm
    refine (((selfAdjoint.contDiff_subtype_val ℝ).contMDiff.comp
      (contMDiff_snd.comp hsymm)).codRestrict_submodule
        (.of_finiteDimensional_quotient (Submodule.isClosed_of_finiteDimensional _)) fun g ↦ by
          simpa only [Function.comp_apply, hsnd] using
            ((realifyUnitaryCartanHomeomorph hG hH hstar hfin).symm g).2.property).congr fun g ↦
        Subtype.ext (hsnd g).symm

variable (G) in
/-- **The smooth Cartan decomposition of a closed matrix group with realified unitary compact
part.** Let `G` be a closed subgroup of `GL (n ⊕ n) ℝ`, stable under transposition, with finitely
many connected components, whose orthogonal elements are the realified unitary matrices. Give `G`
a manifold structure for which its inclusion into `GL (n ⊕ n) ℝ` is a smooth embedding. Then
`(U, X) ↦ realify U * exp X` is a diffeomorphism from the product of the unitary group `U(n)`, with
its native Lie group structure, and the symmetric part `𝔭_G` of the Lie algebra of `G` onto `G`.

Matrices carry the `ℓ²` operator norm: open the `Matrix.Norms.L2Operator` scope and enable
`Matrix.l2OpNormedAlgebraReal` as a local instance. -/
def realifyUnitaryCartanDiffeomorph :
    (unitaryGroup n ℂ × G.hermitianLieSubmodule) ≃ₘ^∞⟮
      (Unitary.model (Matrix n n ℂ)).prod 𝓘(ℝ, G.hermitianLieSubmodule), 𝓘(ℝ, E)⟯ G where
  toEquiv := (realifyUnitaryCartanHomeomorph hG hH hstar hfin).toEquiv
  contMDiff_toFun := contMDiff_realifyUnitaryCartanHomeomorph hG hH hstar hfin hGe
  contMDiff_invFun := contMDiff_realifyUnitaryCartanHomeomorph_symm hG hH hstar hfin hGe

/-- The smooth Cartan decomposition of `G` sends `(U, X)` to `realify U * exp X`. -/
@[simp]
theorem val_realifyUnitaryCartanDiffeomorph_apply
    (p : unitaryGroup n ℂ × G.hermitianLieSubmodule) :
    ((G.realifyUnitaryCartanDiffeomorph hG hH hstar hfin hGe p : GL (n ⊕ n) ℝ) :
        Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      (p.1 : Matrix n n ℂ).realify * NormedSpace.exp (p.2 : Matrix (n ⊕ n) (n ⊕ n) ℝ) :=
  val_realifyUnitaryCartanHomeomorph_apply hG hH hstar hfin p

/-- The unitary factor of the smooth Cartan decomposition of `g ∈ G` realifies to the orthogonal
polar factor of `g`. -/
@[simp]
theorem realify_realifyUnitaryCartanDiffeomorph_symm_apply_fst (g : G) :
    ((((G.realifyUnitaryCartanDiffeomorph hG hH hstar hfin hGe).symm g).1 : unitaryGroup n ℂ) :
        Matrix n n ℂ).realify =
      ((g : GL (n ⊕ n) ℝ).polarUnitary : Matrix (n ⊕ n) (n ⊕ n) ℝ) :=
  realify_realifyUnitaryCartanHomeomorph_symm_apply_fst hG hH hstar hfin g

/-- The symmetric factor of the smooth Cartan decomposition of `g ∈ G` is the logarithm of
`√(gᵀ g)`. -/
@[simp]
theorem coe_realifyUnitaryCartanDiffeomorph_symm_apply_snd (g : G) :
    (((G.realifyUnitaryCartanDiffeomorph hG hH hstar hfin hGe).symm g).2 :
        Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      cfc Real.log (CFC.sqrt (star ((g : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) *
        ((g : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ))) :=
  coe_realifyUnitaryCartanHomeomorph_symm_apply_snd hG hH hstar hfin g

end Subgroup

/-! ### The real symplectic group -/

namespace TauCeti.GLSymplectic

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The symmetric part of the Lie algebra of `Sp(2n, ℝ)` consists of the symmetric matrices in the
symplectic Lie algebra `𝔰𝔭(2n, ℝ)`. -/
theorem mem_hermitianLieSubmodule_iff {X : Matrix (n ⊕ n) (n ⊕ n) ℝ} :
    X ∈ (GLSymplectic n ℝ).hermitianLieSubmodule ↔
      X.IsHermitian ∧ X ∈ LieAlgebra.Symplectic.sp n ℝ := by
  rw [Subgroup.mem_hermitianLieSubmodule,
    Subgroup.mem_linearLieSubalgebra_iff (isClosed_GLSymplectic n ℝ),
    Subgroup.mem_linearLieAlgebra_iff, ← isHermitian_iff_isSelfAdjoint]
  simp only [mem_iff_mem_symplecticGroup, expUnit_coe,
    forall_exp_smul_mem_symplecticGroup_iff_mem_sp]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E (GLSymplectic n ℝ)]
  (hGe : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Matrix (n ⊕ n) (n ⊕ n) ℝ) ∞
    (Subtype.val : GLSymplectic n ℝ → GL (n ⊕ n) ℝ))

/-- **The smooth Cartan decomposition of the real symplectic group**: for any manifold structure on
`Sp(2n, ℝ)` whose inclusion into `GL (n ⊕ n) ℝ` is a smooth embedding, `(U, X) ↦ realify U * exp X`
is a diffeomorphism from the product of the unitary group `U(n)` and the symmetric matrices in
`𝔰𝔭(2n, ℝ)` (`TauCeti.GLSymplectic.mem_hermitianLieSubmodule_iff`) onto `Sp(2n, ℝ)`. It has the
formula of the Cartan homeomorphism `TauCeti.GLSymplectic.cartanHomeomorph`.

Matrices carry the `ℓ²` operator norm: open the `Matrix.Norms.L2Operator` scope and enable
`Matrix.l2OpNormedAlgebraReal` as a local instance. -/
def cartanDiffeomorph :
    (unitaryGroup n ℂ × (GLSymplectic n ℝ).hermitianLieSubmodule) ≃ₘ^∞⟮
      (Unitary.model (Matrix n n ℂ)).prod 𝓘(ℝ, (GLSymplectic n ℝ).hermitianLieSubmodule),
      𝓘(ℝ, E)⟯ GLSymplectic n ℝ :=
  (GLSymplectic n ℝ).realifyUnitaryCartanDiffeomorph inf_unitarySubgroup
    (isClosed_GLSymplectic n ℝ) (fun _ ↦ star_mem) inferInstance hGe

/-- The smooth Cartan decomposition of `Sp(2n, ℝ)` sends `(U, X)` to `realify U * exp X`. -/
@[simp]
theorem val_cartanDiffeomorph_apply
    (p : unitaryGroup n ℂ × (GLSymplectic n ℝ).hermitianLieSubmodule) :
    ((cartanDiffeomorph hGe p : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      (p.1 : Matrix n n ℂ).realify * NormedSpace.exp (p.2 : Matrix (n ⊕ n) (n ⊕ n) ℝ) :=
  Subgroup.val_realifyUnitaryCartanDiffeomorph_apply _ _ _ _ hGe p

/-- The unitary factor of the smooth Cartan decomposition of `A ∈ Sp(2n, ℝ)` realifies to the
orthogonal polar factor of `A`. -/
@[simp]
theorem realify_cartanDiffeomorph_symm_apply_fst (A : GLSymplectic n ℝ) :
    ((((cartanDiffeomorph hGe).symm A).1 : unitaryGroup n ℂ) : Matrix n n ℂ).realify =
      ((A : GL (n ⊕ n) ℝ).polarUnitary : Matrix (n ⊕ n) (n ⊕ n) ℝ) :=
  Subgroup.realify_realifyUnitaryCartanDiffeomorph_symm_apply_fst _ _ _ _ hGe A

/-- The unitary factor of the smooth Cartan decomposition of `A ∈ Sp(2n, ℝ)` is the orthogonal
polar factor `TauCeti.GLSymplectic.polarUnitary A` of the direct polar argument, under the
identification `Matrix.unitaryGroupEquivSymplecticInfOrthogonal` of `U(n)` with
`Sp(2n, ℝ) ∩ O(2n)`. -/
theorem unitaryGroupEquivSymplecticInfOrthogonal_cartanDiffeomorph_symm_apply_fst
    (A : GLSymplectic n ℝ) :
    unitaryGroupEquivSymplecticInfOrthogonal ((cartanDiffeomorph hGe).symm A).1 =
      polarUnitary A :=
  Subtype.ext (Units.ext (by simp))

/-- The symmetric factor of the smooth Cartan decomposition of `A ∈ Sp(2n, ℝ)` is the logarithm of
its positive polar factor `√(Aᵀ A)`. -/
@[simp]
theorem coe_cartanDiffeomorph_symm_apply_snd (A : GLSymplectic n ℝ) :
    ((((cartanDiffeomorph hGe).symm A).2 : (GLSymplectic n ℝ).hermitianLieSubmodule) :
        Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      cfc Real.log (CFC.sqrt (star ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) *
        ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ))) :=
  Subgroup.coe_realifyUnitaryCartanDiffeomorph_symm_apply_snd _ _ _ _ hGe A

end TauCeti.GLSymplectic

/-! ### The realified complex general linear group -/

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The symmetric part of the Lie algebra of the realified `GL(n, ℂ)` consists of the symmetric
matrices commuting with `J`. -/
theorem mem_hermitianLieSubmodule_range_realify_iff {X : Matrix (n ⊕ n) (n ⊕ n) ℝ} :
    X ∈ (realify n ℂ).range.hermitianLieSubmodule ↔ X.IsHermitian ∧ Commute (J n ℝ) X := by
  rw [Subgroup.mem_hermitianLieSubmodule,
    Subgroup.mem_linearLieSubalgebra_iff (isClosed_range_realify n ℂ),
    Subgroup.mem_linearLieAlgebra_iff, ← isHermitian_iff_isSelfAdjoint]
  simp only [mem_range_realify_iff, expUnit_coe]
  exact and_congr_right fun hX ↦ ⟨fun h ↦ hX.commute_exp_iff.1 (by simpa using h 1),
    fun h t ↦ (h.smul_right t).exp_right⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ChartedSpace E (realify n ℂ).range]
  (hGe : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Matrix (n ⊕ n) (n ⊕ n) ℝ) ∞
    (Subtype.val : (realify n ℂ).range → GL (n ⊕ n) ℝ))

/-- **The smooth Cartan decomposition of the realified complex general linear group**: for any
manifold structure on the subgroup `C_ℝ` of `GL (n ⊕ n) ℝ` of invertible real matrices commuting
with `J` whose inclusion is a smooth embedding, `(U, X) ↦ realify U * exp X` is a diffeomorphism
from the product of the unitary group `U(n)` and the symmetric matrices commuting with `J`
(`Matrix.GeneralLinearGroup.mem_hermitianLieSubmodule_range_realify_iff`) onto `C_ℝ`. It has the
formula of the Cartan homeomorphism `Matrix.GeneralLinearGroup.realifyCartanHomeomorph`.

Matrices carry the `ℓ²` operator norm: open the `Matrix.Norms.L2Operator` scope and enable
`Matrix.l2OpNormedAlgebraReal` as a local instance. -/
def realifyCartanDiffeomorph :
    (unitaryGroup n ℂ × (realify n ℂ).range.hermitianLieSubmodule) ≃ₘ^∞⟮
      (Unitary.model (Matrix n n ℂ)).prod 𝓘(ℝ, (realify n ℂ).range.hermitianLieSubmodule),
      𝓘(ℝ, E)⟯ (realify n ℂ).range :=
  (realify n ℂ).range.realifyUnitaryCartanDiffeomorph
    (inf_comm (realify n ℂ).range _ ▸ unitarySubgroup_inf_range_realify)
    (isClosed_range_realify n ℂ) (fun _ ↦ star_mem_range_realify) inferInstance hGe

/-- The smooth Cartan decomposition of the realified `GL(n, ℂ)` sends `(U, X)` to
`realify U * exp X`. -/
@[simp]
theorem val_realifyCartanDiffeomorph_apply
    (p : unitaryGroup n ℂ × (realify n ℂ).range.hermitianLieSubmodule) :
    ((realifyCartanDiffeomorph hGe p : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      (p.1 : Matrix n n ℂ).realify * NormedSpace.exp (p.2 : Matrix (n ⊕ n) (n ⊕ n) ℝ) :=
  Subgroup.val_realifyUnitaryCartanDiffeomorph_apply _ _ _ _ hGe p

/-- The unitary factor of the smooth Cartan decomposition of an element `A` of the realified
`GL(n, ℂ)` realifies to the orthogonal polar factor of `A`. -/
@[simp]
theorem realify_realifyCartanDiffeomorph_symm_apply_fst (A : (realify n ℂ).range) :
    ((((realifyCartanDiffeomorph hGe).symm A).1 : unitaryGroup n ℂ) : Matrix n n ℂ).realify =
      ((A : GL (n ⊕ n) ℝ).polarUnitary : Matrix (n ⊕ n) (n ⊕ n) ℝ) :=
  Subgroup.realify_realifyUnitaryCartanDiffeomorph_symm_apply_fst _ _ _ _ hGe A

/-- The symmetric factor of the smooth Cartan decomposition of an element `A` of the realified
`GL(n, ℂ)` is the logarithm of its positive polar factor `√(Aᵀ A)`. -/
@[simp]
theorem coe_realifyCartanDiffeomorph_symm_apply_snd (A : (realify n ℂ).range) :
    ((((realifyCartanDiffeomorph hGe).symm A).2 : (realify n ℂ).range.hermitianLieSubmodule) :
        Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      cfc Real.log (CFC.sqrt (star ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) *
        ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ))) :=
  Subgroup.coe_realifyUnitaryCartanDiffeomorph_symm_apply_snd _ _ _ _ hGe A

end Matrix.GeneralLinearGroup
