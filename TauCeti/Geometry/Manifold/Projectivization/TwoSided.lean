/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Geometry.Manifold.Projectivization.RealSphereCover
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.Geometry.Manifold.Orientation.Sphere.Basic
import TauCeti.Geometry.Sphere.Connected

/-!
# The orientation obstruction for projective collars

The orientation obstruction for positive even-dimensional real projective space
persists after taking a product with an open interval. A local diffeomorphism on
that product would pull back an ambient orientation. In dimension two this
excludes a smooth two-sided collar of a real projective plane.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 0.3, footnote 2.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Function Metric Module Set TopologicalSpace TauCeti.Manifold.Orientation
open scoped ContDiff LinearAlgebra.Projectivization Manifold

namespace TauCeti.RealProjectiveSpace

/-- The product of a positive even-dimensional real projective space with a nonempty open
interval admits no local diffeomorphism into an oriented manifold. -/
theorem not_exists_isLocalDiffeomorphAt_projectivization_prod_Ioo
    {n : ℕ} [NeZero n] (hn : Even n)
    {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold J 1 N]
    (o : TauCeti.Manifold.Orientation J N (Fin (n + 1))) {a b : ℝ} (hab : a < b) :
    ¬ ∃ f : (ℙ ℝ (Fin (n + 1) → ℝ)) × ℝ → N, ∀ p ∈ univ ×ˢ Ioo a b,
      IsLocalDiffeomorphAt (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ)) J 1 f p := by
  rintro ⟨f, hf⟩
  let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  let U : Opens (S × ℝ) := ⟨univ ×ˢ Ioo a b, isOpen_univ.prod isOpen_Ioo⟩
  let _ : ConnectedSpace S := connectedSpace_sphere n
  have hU : IsConnected U.carrier := isConnected_univ.prod (isConnected_Ioo hab)
  let _ : ConnectedSpace U := isConnected_iff_connectedSpace.mp hU
  let π := homeomorphProjectivization n ∘ mk n
  let p : U → (ℙ ℝ (Fin (n + 1) → ℝ)) × ℝ := fun x ↦ (π x.val.1, x.val.2)
  let g : U → N := f ∘ p
  have hπ := (isLocalDiffeomorph_homeomorphProjectivization_comp_mk n).of_le
    (by simp : (1 : ℕ∞ω) ≤ ω)
  have hId : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) 1 (id : ℝ → ℝ) :=
    (Diffeomorph.refl 𝓘(ℝ) ℝ 1).isLocalDiffeomorph
  have hg : IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) J 1 g := fun x ↦ by
    have hsub : IsLocalDiffeomorphAt ((𝓡 n).prod 𝓘(ℝ)) ((𝓡 n).prod 𝓘(ℝ)) 1
        (Subtype.val : U → S × ℝ) x := isLocalDiffeomorph_subtype_val x
    have hprod : IsLocalDiffeomorphAt ((𝓡 n).prod 𝓘(ℝ))
        (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ)) 1 p x :=
      IsLocalDiffeomorphAt.comp _ _ hsub ((hπ.prodMap hId) x.val)
    exact IsLocalDiffeomorphAt.comp _ _ hprod (hf (p x) ⟨trivial, x.property.2⟩)
  let q := o.pullback hg.contMDiff
    (fun x ↦ (hg x).isInvertible_mfderiv one_ne_zero) (by simp)
  let d : U → U := fun x ↦ ⟨(-x.val.1, x.val.2), ⟨trivial, x.property.2⟩⟩
  have hd : Subtype.val ∘ d = Prod.map Neg.neg id ∘ Subtype.val := rfl
  have hD : ContMDiff ((𝓡 n).prod 𝓘(ℝ)) ((𝓡 n).prod 𝓘(ℝ)) ∞ d := by
    apply (ContMDiff.subtypeVal_comp_iff U d).mp
    rw [hd]
    exact (contMDiff_neg_sphere.prodMap contMDiff_id).comp contMDiff_subtypeVal
  have hgD : g ∘ d = g := funext fun x ↦
    congrArg (fun y ↦ f (homeomorphProjectivization n y, x.val.2)) (mk_neg n x.val.1)
  let s : S := Classical.choice ((NormedSpace.sphere_nonempty
    (x := (0 : EuclideanSpace ℝ (Fin (n + 1))))).mpr zero_le_one).coe_sort
  let x : U := ⟨(s, (a + b) / 2), ⟨trivial, by constructor <;> linarith⟩⟩
  have hgp (y : U) : IsOrientationPreservingAt q o g y :=
    o.isOrientationPreservingAt_pullback _ _ _ y
  have hpres : IsOrientationPreservingAt q q d x :=
    (hgp (d x)).of_comp (hgD.symm ▸ hgp x) (hD.mdifferentiableAt (by simp))
  have hsign := orientationSign_of_isOrientationPreservingAt hpres
  rw [orientationSign_of_comp_eq_prodMap_neg_sphere U d hd q x, hn.add_one.neg_one_pow] at hsign
  norm_num at hsign

end TauCeti.RealProjectiveSpace
