/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.OpenSubset
public import TauCeti.Topology.Homeomorph.Prod
public import TauCeti.Topology.Sets.Opens.Prod
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Real interval reparametrizations

An increasing real diffeomorphism taking one pair of endpoints to another restricts to a
product-strip diffeomorphism. Its forward and inverse maps keep the manifold coordinate and
apply the real coordinate change in the interval direction. `TauCeti.prodIooOpens` records the
open strip, and `Diffeomorph.prodIoo` restricts the coordinate change to it.
`Diffeomorph.prodOpens` identifies a product with an open second factor with the
corresponding open subset of the ambient product manifold. `Diffeomorph.prodIooOpens`
specializes this identification to an open real interval.
The differentials of this identification and its inverse act as the identity on tangent vectors.

See [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
and [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Set TopologicalSpace Manifold
open scoped Manifold ContDiff

namespace Diffeomorph

section Opens

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] {n : ℕ∞ω}

private def prodOpensHomeomorph (V : Opens N) :
    (M × V) ≃ₜ (⊤ ×ˢ V : Opens (M × N)) :=
  (Homeomorph.Set.preimageSnd (X := M) (V : Set N)).symm.trans
    (Homeomorph.setCongr Set.univ_prod.symm)

private theorem prodOpensHomeomorph_apply_coe {V : Opens N} (p : M × V) :
    (prodOpensHomeomorph V p : M × N) = (p.1, p.2.val) := by
  -- The final set congruence changes only the membership proof.
  change ((Homeomorph.Set.preimageSnd (X := M) (V : Set N)).symm p : M × N) = _
  simpa only [Function.comp_apply] using congrFun
    (Homeomorph.Set.subtypeVal_comp_preimageSnd_symm (X := M) (t := (V : Set N))) p

private theorem prodOpensHomeomorph_symm_apply_coe {V : Opens N}
    (p : (⊤ ×ˢ V : Opens (M × N))) :
    let q := (prodOpensHomeomorph V).symm p
    (q.1, q.2.val) = p.val := by
  -- Going back through the set congruence likewise keeps the underlying pair.
  let r := Homeomorph.setCongr (Set.univ_prod (α := M) (t := (V : Set N))) p
  change ((Homeomorph.Set.preimageSnd (X := M) (V : Set N) r).1,
    (Homeomorph.Set.preimageSnd (X := M) (V : Set N) r).2.val) = r.val
  have h := congrFun
    (Homeomorph.Set.subtypeVal_comp_preimageSnd_symm (X := M) (t := (V : Set N)))
    (Homeomorph.Set.preimageSnd (X := M) (V : Set N) r)
  simpa only [Function.comp_apply, Homeomorph.symm_apply_apply] using h.symm

/-- The product with an open second factor is diffeomorphic to the corresponding open subset
of the ambient product manifold. -/
def prodOpens (V : Opens N) :
    (M × V) ≃ₘ^n⟮I.prod J, I.prod J⟯ (⊤ ×ˢ V : Opens (M × N)) where
  toEquiv := (prodOpensHomeomorph V).toEquiv
  contMDiff_toFun := by
    apply (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
    exact (contMDiff_fst.prodMk (contMDiff_subtypeVal.comp contMDiff_snd)).congr fun p ↦
      prodOpensHomeomorph_apply_coe p
  contMDiff_invFun := by
    let inv : (⊤ ×ˢ V : Opens (M × N)) → M × V := (prodOpensHomeomorph V).symm
    have hfst : ContMDiff (I.prod J) I n (fun p ↦ (inv p).1) := by
      have h : ContMDiff (I.prod J) I n (fun p : (⊤ ×ˢ V : Opens (M × N)) ↦ p.val.1) :=
        contMDiff_fst.comp contMDiff_subtypeVal
      exact h.congr fun p ↦ congrArg Prod.fst (prodOpensHomeomorph_symm_apply_coe p)
    have hsnd : ContMDiff (I.prod J) J n (fun p ↦ (inv p).2) := by
      apply (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
      exact (contMDiff_snd.comp contMDiff_subtypeVal).congr fun p ↦
        congrArg Prod.snd (prodOpensHomeomorph_symm_apply_coe p)
    exact hfst.prodMk (N' := V) hsnd

/-- The open product diffeomorphism retains both ambient coordinates. -/
@[simp]
theorem prodOpens_apply_coe {V : Opens N} (p : M × V) :
    (prodOpens (I := I) (J := J) (n := n) V p : M × N) = (p.1, p.2.val) :=
  prodOpensHomeomorph_apply_coe p

/-- The inverse of the open product diffeomorphism retains the first ambient coordinate. -/
@[simp]
theorem prodOpens_symm_apply_fst {V : Opens N} (p : (⊤ ×ˢ V : Opens (M × N))) :
    ((prodOpens (I := I) (J := J) (n := n) V).symm p).1 = p.val.1 :=
  congrArg Prod.fst (prodOpensHomeomorph_symm_apply_coe p)

/-- The inverse of the open product diffeomorphism retains the second ambient coordinate. -/
@[simp]
theorem prodOpens_symm_apply_snd_coe {V : Opens N} (p : (⊤ ×ˢ V : Opens (M × N))) :
    (((prodOpens (I := I) (J := J) (n := n) V).symm p).2 : N) = p.val.2 :=
  congrArg Prod.snd (prodOpensHomeomorph_symm_apply_coe p)

-- Compute the differential before simplifying the coercions of the product maps.
/-- The differential of the open product identification is the identity on the common model
space. -/
@[simp↓]
theorem mfderiv_prodOpens_apply (V : Opens N) (p : M × V) (u : TangentSpace (I.prod J) p) :
    mfderiv (I.prod J) (I.prod J) (prodOpens (I := I) (J := J) (n := n) V) p u = u := by
  let e := prodOpens (I := I) (J := J) (M := M) (n := n) V
  have he : (Subtype.val : (⊤ ×ˢ V : Opens (M × N)) → M × N) ∘ e =
      Prod.map id (Subtype.val : V → N) := by
    funext q
    exact prodOpens_apply_coe (I := I) (J := J) (n := n) q
  rw [← TauCeti.Manifold.mfderiv_subtype_val_comp_apply (I := I.prod J) (J := I.prod J)
    (f := e), he]
  have h := TauCeti.Manifold.mfderiv_prodMap_apply (p := p) (I := I) (I' := I)
    (J := J) (J' := J) mdifferentiableAt_id
    ((contMDiff_subtypeVal (I := J)).mdifferentiableAt one_ne_zero)
    (TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := J) p u)
  rw [ContinuousLinearEquiv.symm_apply_apply, mfderiv_id, ContinuousLinearMap.id_apply,
    TauCeti.Manifold.mfderiv_subtype_val_apply, TauCeti.Manifold.tangentSpaceProdEquiv_symm_apply,
    TauCeti.Manifold.tangentSpaceProdEquiv_apply] at h
  exact h

/-- The differential of the inverse open product identification is the identity on the common
model space. -/
@[simp↓]
theorem mfderiv_prodOpens_symm_apply (V : Opens N) (p : (⊤ ×ˢ V : Opens (M × N)))
    (u : TangentSpace (I.prod J) p) :
    mfderiv (I.prod J) (I.prod J) (prodOpens (I := I) (J := J) (n := n) V).symm p u = u := by
  let e := prodOpens (I := I) (J := J) (M := M) (n := 1) V
  -- The underlying maps are independent of the regularity index.
  have hfun : ((prodOpens (I := I) (J := J) (M := M) (n := n) V).symm : _ → _) =
      (e.symm : _ → _) := rfl
  rw [hfun]
  obtain ⟨q, rfl⟩ := e.surjective p
  exact (mfderiv_prodOpens_apply (I := I) (J := J) (n := 1) V q _).symm.trans
    (e.mfderiv_apply_mfderiv_symm_apply one_ne_zero q u)

end Opens

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

/-- The product with an open real interval is diffeomorphic to the strip in the ambient
product manifold. -/
noncomputable def prodIooOpens (a b : ℝ) :
    (M × Opens.mk (Ioo a b) isOpen_Ioo) ≃ₘ^n⟮I.prod 𝓘(ℝ), I.prod 𝓘(ℝ)⟯
      TauCeti.prodIooOpens M a b :=
  prodOpens ⟨Ioo a b, isOpen_Ioo⟩

/-- The open product diffeomorphism specializes to the canonical strip diffeomorphism. -/
theorem prodOpens_Ioo (a b : ℝ) :
    prodOpens (I := I) (J := 𝓘(ℝ)) (M := M) (n := n) ⟨Ioo a b, isOpen_Ioo⟩ =
      prodIooOpens a b := (rfl)

/-- The canonical strip diffeomorphism retains both ambient coordinates. -/
@[simp]
theorem prodIooOpens_apply_coe {a b : ℝ} (p : M × Opens.mk (Ioo a b) isOpen_Ioo) :
    (prodIooOpens (I := I) (n := n) a b p : M × ℝ) = (p.1, p.2.val) :=
  prodOpens_apply_coe (I := I) (J := 𝓘(ℝ)) (n := n) (V := ⟨Ioo a b, isOpen_Ioo⟩) p

/-- The inverse of the canonical strip diffeomorphism retains the first ambient coordinate. -/
@[simp]
theorem prodIooOpens_symm_apply_fst {a b : ℝ} (p : TauCeti.prodIooOpens M a b) :
    ((prodIooOpens (I := I) (n := n) a b).symm p).1 = p.val.1 :=
  prodOpens_symm_apply_fst (I := I) (J := 𝓘(ℝ)) (n := n) (V := ⟨Ioo a b, isOpen_Ioo⟩) p

/-- The inverse of the canonical strip diffeomorphism retains the real coordinate. -/
@[simp]
theorem prodIooOpens_symm_apply_snd_coe {a b : ℝ} (p : TauCeti.prodIooOpens M a b) :
    (((prodIooOpens (I := I) (n := n) a b).symm p).2 : ℝ) = p.val.2 :=
  prodOpens_symm_apply_snd_coe (I := I) (J := 𝓘(ℝ)) (n := n) (V := ⟨Ioo a b, isOpen_Ioo⟩) p

-- Compute the differential before simplifying the coercions of the strip maps.
/-- The differential of the strip identification is the identity on the common model space. -/
@[simp↓]
theorem mfderiv_prodIooOpens_apply (a b : ℝ) (p : M × Opens.mk (Ioo a b) isOpen_Ioo)
    (u : TangentSpace (I.prod 𝓘(ℝ)) p) :
    mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (prodIooOpens (I := I) (n := n) a b) p u = u :=
  mfderiv_prodOpens_apply (I := I) (J := 𝓘(ℝ)) (n := n) ⟨Ioo a b, isOpen_Ioo⟩ p u

/-- The differential of the inverse strip identification is the identity on the common model
space. -/
@[simp↓]
theorem mfderiv_prodIooOpens_symm_apply (a b : ℝ) (p : TauCeti.prodIooOpens M a b)
    (u : TangentSpace (I.prod 𝓘(ℝ)) p) :
    mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (prodIooOpens (I := I) (n := n) a b).symm p u =
      u :=
  mfderiv_prodOpens_symm_apply (I := I) (J := 𝓘(ℝ)) (n := n) ⟨Ioo a b, isOpen_Ioo⟩ p u

/-- Restrict an increasing real diffeomorphism to the product strips determined by two
corresponding pairs of endpoints. -/
noncomputable def prodIoo (Ψ : ℝ ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono Ψ)
    {a b c d : ℝ} (ha : Ψ a = c) (hb : Ψ b = d) :
    TauCeti.prodIooOpens M a b ≃ₘ^n⟮I.prod 𝓘(ℝ), I.prod 𝓘(ℝ)⟯
      TauCeti.prodIooOpens M c d :=
  ((Diffeomorph.refl I M n).prodCongr Ψ).subtype fun p ↦ by
    simp only [TauCeti.mem_prodIooOpens, Diffeomorph.coe_prodCongr, Prod.map_snd]
    rw [← ha, ← hb, hmono.lt_iff_lt, hmono.lt_iff_lt]

/-- The product-strip restriction keeps the first coordinate and applies the real
coordinate change to the second. -/
@[simp]
theorem prodIoo_apply_coe (Ψ : ℝ ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono Ψ)
    {a b c d : ℝ} (ha : Ψ a = c) (hb : Ψ b = d)
    (p : TauCeti.prodIooOpens M a b) :
    (Ψ.prodIoo (I := I) hmono ha hb p : M × ℝ) = (p.val.1, Ψ p.val.2) := by
  simp only [prodIoo, Diffeomorph.subtype_apply_coe, Diffeomorph.coe_prodCongr,
    Diffeomorph.coe_refl, Prod.map_apply', id_eq]

/-- The inverse product-strip restriction keeps the first coordinate and applies the inverse
real coordinate change to the second. -/
@[simp]
theorem prodIoo_symm_apply_coe (Ψ : ℝ ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono Ψ)
    {a b c d : ℝ} (ha : Ψ a = c) (hb : Ψ b = d)
    (p : TauCeti.prodIooOpens M c d) :
    ((Ψ.prodIoo (I := I) hmono ha hb).symm p : M × ℝ) = (p.val.1, Ψ.symm p.val.2) := by
  simp only [prodIoo, Diffeomorph.subtype_symm_apply_coe, Diffeomorph.prodCongr_symm,
    Diffeomorph.coe_prodCongr, Diffeomorph.symm_refl, Diffeomorph.coe_refl,
    Prod.map_apply', id_eq]

end Diffeomorph
