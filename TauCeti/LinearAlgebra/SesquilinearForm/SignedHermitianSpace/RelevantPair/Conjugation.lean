/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Conjugation
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.RelevantPair.Basic

/-!
# Extending a conjugation across a relevant frame

Let `f` be a frame of a relevant pair `i : W → V` of hermitian spaces over a commutative ring
`K` with involution `σ`, so that `V = i W ⊕ (H^r ⊥ ⟨a⟩)`. A conjugation `c_W` of `W`, for
instance the coefficient conjugation in an orthogonal basis, extends to the conjugation
`c_V = c_W ⊕ c₀` of `V`, where `c₀` conjugates the coordinates of the complement
`H^r ⊥ ⟨a⟩` in the frame (`TauCeti.SignedHermitianSpace.RelevantFrame.conjugation`). It fixes the
hyperbolic vectors and the line vector of the frame, and it is the only conjugation of `V`
extending `c_W` with this property
(`TauCeti.SignedHermitianSpace.RelevantFrame.eq_conjugation`).

## Main definitions

* `TauCeti.SignedHermitianSpace.Conjugation.relevantComplement`: the coordinatewise conjugation
  of `H^r ⊥ ⟨a⟩`.
* `TauCeti.SignedHermitianSpace.RelevantFrame.conjugation`: the extension of a conjugation of
  `W` to `V` fixing the frame.

## Main statements

* `TauCeti.SignedHermitianSpace.RelevantFrame.eq_conjugation`: uniqueness of the extension.

## References

* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical
  L-values, and restriction problems in the representation theory of classical groups*,
  Astérisque 346 (2012), 1–109, §12.
-/

public section

namespace TauCeti

namespace SignedHermitianSpace

variable {K W V : Type*} [CommRing K] {σ : K →+* K}
  [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
  {HW : SignedHermitianSpace K W σ 1} {HV : SignedHermitianSpace K V σ 1}
  {i : W →ₗ[K] V} {r : ℕ}

/-! ### The conjugation of the relevant complement -/

namespace Conjugation

variable [RingHomInvPair σ σ]

/-- The **coordinatewise conjugation** `((u, v), c) ↦ ((σ u, σ v), σ c)` of the relevant
complement `H^r ⊥ ⟨a⟩`: the Gram matrix of its standard basis has entries `0`, `1` and `a`, all
fixed by `σ`. -/
def relevantComplement (a : K) (ha : σ a = a) (hu : IsUnit a) :
    Conjugation (relevantComplement K σ r a ha hu) where
  toSemilinearMap :=
    { toFun p := ((σ ∘ p.1.1, σ ∘ p.1.2), σ ∘ p.2)
      map_add' p q := by ext <;> simp
      map_smul' b p := by ext <;> simp }
  involutive' p := by ext <;> simp
  map_app' p q := by simp [map_sum, ha]

/-- The conjugation of `H^r ⊥ ⟨a⟩` applies `σ` to every coordinate. -/
@[simp]
theorem relevantComplement_apply (a : K) (ha : σ a = a) (hu : IsUnit a)
    (p : ((Fin r → K) × (Fin r → K)) × (Fin 1 → K)) :
    relevantComplement a ha hu p = ((σ ∘ p.1.1, σ ∘ p.1.2), σ ∘ p.2) :=
  (rfl)

end Conjugation

namespace RelevantFrame

variable (f : RelevantFrame HW HV i r)

/-! ### Extending a conjugation across a frame -/

section Conjugation

variable [RingHomInvPair σ σ] (cW : Conjugation HW)

/-- **The extension of a conjugation across a frame.** A conjugation `c_W` of `W` extends to the
conjugation `c_W ⊕ c₀` of `V = i W ⊕ (H^r ⊥ ⟨a⟩)`, where `c₀` applies `σ` to the coordinates of
the complement in the frame. It fixes the vectors `xₖ`, `yₖ` and `e` of the frame, and is the
unique conjugation extending `c_W` that does
(`TauCeti.SignedHermitianSpace.RelevantFrame.eq_conjugation`). -/
noncomputable def conjugation : Conjugation HV :=
  (cW.prod (Conjugation.relevantComplement _ _ _)).map f.isometryEquiv

/-- The extended conjugation is `c_W ⊕ c₀` in the model `W ⊥ (H^r ⊥ ⟨a⟩)` of the frame. -/
theorem conjugation_isometryEquiv (p : W × (((Fin r → K) × (Fin r → K)) × (Fin 1 → K))) :
    f.conjugation cW (f.isometryEquiv p) =
      f.isometryEquiv (cW p.1, ((σ ∘ p.2.1.1, σ ∘ p.2.1.2), σ ∘ p.2.2)) := by
  simp [conjugation, -isometryEquiv_apply]

/-- The extended conjugation extends `c_W` along `i`. -/
@[simp]
theorem conjugation_apply_apply (w : W) : f.conjugation cW (i w) = i (cW w) := by
  simpa [Pi.comp_zero] using f.conjugation_isometryEquiv cW (w, 0)

/-- The extended conjugation applies `σ` to the coordinates of the complement in the frame. -/
theorem conjugation_relevantComplementMap (p : ((Fin r → K) × (Fin r → K)) × (Fin 1 → K)) :
    f.conjugation cW (relevantComplementMap K f.x f.y f.e p) =
      relevantComplementMap K f.x f.y f.e ((σ ∘ p.1.1, σ ∘ p.1.2), σ ∘ p.2) := by
  simpa using f.conjugation_isometryEquiv cW (0, p)

/-- The extended conjugation fixes the hyperbolic vectors `xₖ`. -/
@[simp]
theorem conjugation_apply_x (k : Fin r) : f.conjugation cW (f.x k) = f.x k := by
  simpa [Pi.single_apply, apply_ite σ] using
    f.conjugation_relevantComplementMap cW ((Pi.single k 1, 0), 0)

/-- The extended conjugation fixes the dual hyperbolic vectors `yₖ`. -/
@[simp]
theorem conjugation_apply_y (k : Fin r) : f.conjugation cW (f.y k) = f.y k := by
  simpa [Pi.single_apply, apply_ite σ] using
    f.conjugation_relevantComplementMap cW ((0, Pi.single k 1), 0)

/-- The extended conjugation fixes the line vector `e`. -/
@[simp]
theorem conjugation_apply_e : f.conjugation cW f.e = f.e := by
  simpa using f.conjugation_relevantComplementMap cW ((0, 0), fun _ ↦ 1)

/-- **Uniqueness of the extension.** A conjugation of `V` extending `c_W` along `i` and fixing the
vectors `xₖ`, `yₖ` and `e` of the frame is the extension `f.conjugation c_W`. -/
theorem eq_conjugation {cV : Conjugation HV} (hi : ∀ w, cV (i w) = i (cW w))
    (hx : ∀ k, cV (f.x k) = f.x k) (hy : ∀ k, cV (f.y k) = f.y k) (he : cV f.e = f.e) :
    cV = f.conjugation cW := by
  ext v
  obtain ⟨_, ⟨w, rfl⟩, _, ⟨p, rfl⟩, rfl⟩ :=
    Submodule.mem_sup.1 (f.sup_eq_top ▸ Submodule.mem_top (x := v))
  simp [hi, hx, hy, he, map_sum]

end Conjugation

end RelevantFrame

end SignedHermitianSpace

end TauCeti
