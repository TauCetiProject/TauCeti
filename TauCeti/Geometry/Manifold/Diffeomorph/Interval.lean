/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.Diffeomorph.Prod

/-!
# Real interval reparametrizations

An increasing real diffeomorphism taking one pair of endpoints to another restricts to a
product-strip diffeomorphism. Its forward and inverse maps keep the manifold coordinate and
apply the real coordinate change in the interval direction. `TauCeti.prodIooOpens` records the
open strip, and `Diffeomorph.prodIoo` restricts the coordinate change to it.
`Diffeomorph.prodIooOpens` specializes the general open product identification to an open
real interval. The differentials of this identification and its inverse act as the identity
on tangent vectors.

See [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
and [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Set TopologicalSpace Manifold
open scoped Manifold ContDiff

namespace Diffeomorph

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
