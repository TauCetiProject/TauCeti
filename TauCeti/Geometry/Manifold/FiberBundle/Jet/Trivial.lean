/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.Calculus.Jet.Higher
public import TauCeti.Geometry.Manifold.FiberBundle.Jet
import TauCeti.Geometry.Manifold.VectorBundle.Jet.Basic

/-!
# Section jets of a trivial bundle

For a trivial bundle over a normed space, `TauCeti.FiberJetBundle.trivialEquiv`
identifies a section jet with a jet of a map between the model spaces. The equivalence
preserves the derivative tuple and commutes with truncation. For a section smooth at the
base point, it takes the section jet to the jet of the fibre map.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.FiberJetBundle

variable {𝕜 : Type*} [RCLike 𝕜]
  {D : Type*} [NormedAddCommGroup D] [NormedSpace 𝕜 D]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {r : ℕ} {t : D}

variable (𝕜 E) in
/-- A section jet of a trivial bundle is equivalent to a jet of a map into the fibre. -/
def trivialEquiv (r : ℕ) (t : D) :
    FiberJetBundle 𝓘(𝕜, D) E (Bundle.Trivial D E) r t ≃ JetAt 𝕜 E r t :=
  let e : SymmetricJet 𝕜 D E r ≃ symmetricJets 𝕜 D E r :=
    { toFun := fun A ↦ ⟨SymmetricJet.toJets 𝕜 D E r A, SymmetricJet.toJets_mem A⟩
      invFun := fun A ↦ SymmetricJet.mk A.val A.property
      left_inv := SymmetricJet.mk_toJets
      right_inv := fun _ ↦ Subtype.ext (SymmetricJet.toJets_mk _ _) }
  e.trans (JetAt.coordinatesEquiv r t).symm

/-- The equivalence preserves the full tuple of derivatives. -/
@[simp] theorem coordinates_trivialEquiv
    (A : FiberJetBundle 𝓘(𝕜, D) E (Bundle.Trivial D E) r t) :
    (trivialEquiv 𝕜 E r t A).coordinates = SymmetricJet.toJets 𝕜 D E r A :=
  JetAt.coordinates_coordinatesEquiv_symm
    ⟨SymmetricJet.toJets 𝕜 D E r A, SymmetricJet.toJets_mem A⟩

/-- The inverse equivalence reads the derivative tuple of a map jet. -/
@[simp] theorem toJets_trivialEquiv_symm (j : JetAt 𝕜 E r t) :
    SymmetricJet.toJets 𝕜 D E r ((trivialEquiv 𝕜 E r t).symm j) = j.coordinates := by
  rw [← coordinates_trivialEquiv, Equiv.apply_symm_apply]

/-- Identifying section jets with map jets commutes with forgetting higher derivatives. -/
theorem trivialEquiv_truncate {m : ℕ} (hm : m ≤ r)
    (A : FiberJetBundle 𝓘(𝕜, D) E (Bundle.Trivial D E) r t) :
    trivialEquiv 𝕜 E m t (truncate hm t A) = (trivialEquiv 𝕜 E r t A).truncate hm := by
  apply JetAt.coordinates_injective
  rw [coordinates_trivialEquiv, truncate_def, SymmetricJet.toJets_truncate hm A]
  funext i
  rw [JetAt.coordinates_truncate, jetTruncate_apply, coordinates_trivialEquiv]

/-- The jet of a section smooth at `t` corresponds to the jet of its fibre map at `t`. -/
theorem trivialEquiv_jet {q : D → E} (hq : ContDiffAt 𝕜 ∞ q t) :
    trivialEquiv 𝕜 E r t (jet 𝓘(𝕜, D) E r (V := Bundle.Trivial D E) q t) =
      JetAt.mk q hq := by
  apply JetAt.coordinates_injective
  have hj := JetBundle.toJets_jet_trivial (r := r) (hq.of_le (by simp))
  rw [JetBundle.jet_def] at hj
  rw [coordinates_trivialEquiv, hj]
  exact (funext (JetAt.coordinates_mk _ hq)).symm

end TauCeti.FiberJetBundle
