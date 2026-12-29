/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.RingTheory.Connection.Basic
/-!
# Non-smooth kernel failing to admit a connection
For any prime `p`, `I = (x^p) ⊆ 𝔽_p[x]/(x^{p+1})` satisfies `x · I = 0` while `x^p ⊗ dx ≠ 0` in
`I ⊗_B Ω¹_{B/𝔽_p}`, so `I` admits no `𝔽_p`-connection (`isEmpty_moduleConnection`).
-/
public section
open scoped KaehlerDifferential TensorProduct
namespace TauCeti.Examples.NonSmoothKernel
noncomputable section
variable (p : ℕ) [Fact p.Prime]
/-- The ring `𝔽_p[x]/(x^{p+1})`, generator `x`, and ideal `I = (x^p)`. -/
abbrev RingP := AdjoinRoot (Polynomial.X ^ (p + 1) : Polynomial (ZMod p))
/-- The generator `x` of `𝔽_p[x]/(x^{p+1})`. -/
def genX : RingP p := AdjoinRoot.root (Polynomial.X ^ (p + 1) : Polynomial (ZMod p))
/-- The ideal `I = (x^p) ⊆ 𝔽_p[x]/(x^{p+1})`. -/
def kerI : Ideal (RingP p) := Ideal.span {genX p ^ p}
private theorem genX_smul_eq_zero (m : kerI p) : genX p • m = 0 := by
  have hx : genX p ^ (p + 1) = 0 := by
    simpa [genX] using AdjoinRoot.eval₂_root (Polynomial.X ^ (p + 1) : Polynomial (ZMod p))
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp m.property
  exact Subtype.ext (by change genX p * m.val = 0; rw [hr, ← mul_assoc, ← pow_succ', hx, zero_mul])
private def evalZero : RingP p →ₐ[ZMod p] ZMod p :=
  AdjoinRoot.liftAlgHom (Polynomial.X ^ (p + 1)) (Algebra.ofId (ZMod p) (ZMod p)) 0 (by simp)
private theorem evalZero_eq_of_mul_pow {r s : RingP p} (h : genX p ^ p * r = genX p ^ p * s) :
    evalZero p r = evalZero p s := by
  suffices evalZero p (r - s) = 0 by rw [map_sub, sub_eq_zero] at this; exact this
  obtain ⟨f, hf⟩ := AdjoinRoot.mk_surjective (r - s); rw [← hf]
  have hdvd : (Polynomial.X ^ (p + 1) : Polynomial (ZMod p)) ∣ Polynomial.X ^ p * f := by
    rw [← AdjoinRoot.mk_eq_zero, map_mul, map_pow, hf, mul_sub, sub_eq_zero]; exact h
  rw [pow_succ] at hdvd; obtain ⟨q, hq⟩ := hdvd
  have hXdvd : Polynomial.X ∣ f := ⟨q, mul_left_cancel₀ (pow_ne_zero p Polynomial.X_ne_zero)
    (by rw [hq, mul_assoc])⟩
  obtain ⟨g, rfl⟩ := hXdvd; simp [evalZero, AdjoinRoot.liftAlgHom_mk]
private def dualMap : RingP p →ₐ[ZMod p] DualNumber (ZMod p) :=
  AdjoinRoot.liftAlgHom (Polynomial.X ^ (p + 1)) (Algebra.ofId _ _) DualNumber.eps (by
    rw [Polynomial.eval₂_pow, Polynomial.eval₂_X]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_succ (Fact.out : p.Prime).one_le)
    rw [show p + 1 = k + 2 from hk, pow_add, sq, DualNumber.eps_mul_eps, mul_zero])
/-- `I = (x^p) ⊆ 𝔽_p[x]/(x^{p+1})` admits no `𝔽_p`-connection. -/
theorem isEmpty_moduleConnection :
    IsEmpty (ModuleConnection (KaehlerDifferential.D (ZMod p) (RingP p)) (kerI p)) := by
  refine ⟨fun c ↦ ?_⟩
  let : Module (RingP p) (ZMod p) := Module.compHom (ZMod p) (evalZero p).toRingHom
  have hfst (b : RingP p) : (dualMap p b).fst = evalZero p b := AlgHom.congr_fun
    (AdjoinRoot.algHom_ext (by rw [AlgHom.comp_apply, dualMap, evalZero, AdjoinRoot.liftAlgHom_root,
      AdjoinRoot.liftAlgHom_root, DualNumber.eps, TrivSqZeroExt.fstHom_apply,
      TrivSqZeroExt.fst_inr]) :
      (TrivSqZeroExt.fstHom (ZMod p) (ZMod p) (ZMod p)).comp (dualMap p) = evalZero p) b
  let δ : Derivation (ZMod p) (RingP p) (ZMod p) :=
    { toFun := fun b ↦ (dualMap p b).snd, map_add' := fun _ _ ↦ by simp [map_add]
      map_smul' := fun _ _ ↦ by simp [map_smul, TrivSqZeroExt.snd_smul]
      map_one_eq_zero' := by dsimp; rw [map_one, TrivSqZeroExt.snd_one]
      leibniz' := fun a b ↦ by
        dsimp; rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst, op_smul_eq_mul, smul_eq_mul,
          mul_comm ((dualMap p a).snd)]; rfl }
  let ch (m : kerI p) : RingP p := Classical.choose (Ideal.mem_span_singleton.mp m.property)
  have hch (m : kerI p) : m.val = genX p ^ p * ch m :=
    Classical.choose_spec (Ideal.mem_span_singleton.mp m.property)
  let φ : kerI p →ₗ[RingP p] ZMod p :=
    { toFun := fun m ↦ evalZero p (ch m)
      map_add' := fun m₁ m₂ ↦ by
        rw [← map_add]; exact evalZero_eq_of_mul_pow p (by rw [mul_add, ← hch, ← hch, ← hch]; rfl)
      map_smul' := fun a m ↦ by
        change evalZero p (ch (a • m)) = evalZero p a * evalZero p (ch m)
        rw [← map_mul]; exact evalZero_eq_of_mul_pow p
          (by rw [← mul_assoc, mul_comm (genX p ^ p) a, mul_assoc, ← hch, ← hch]; rfl) }
  let g : kerI p := ⟨genX p ^ p, Ideal.subset_span rfl⟩
  have hleib : g ⊗ₜ[RingP p] KaehlerDifferential.D (ZMod p) (RingP p) (genX p) = 0 := by
    have h0 := c.leibniz (genX p) g; rw [genX_smul_eq_zero, map_zero] at h0
    have hxc : genX p • c g = 0 := by induction c g using TensorProduct.inductionOn with
      | add u v hu hv => rw [smul_add, hu, hv, add_zero]
      | tmul m ω => rw [TensorProduct.smul_tmul', genX_smul_eq_zero, TensorProduct.zero_tmul]
    rw [hxc, zero_add] at h0; exact h0.symm
  let ψ : kerI p ⊗[RingP p] Ω[RingP p⁄ZMod p] →ₗ[RingP p] ZMod p :=
    TensorProduct.lift (LinearMap.mk₂ (RingP p) (fun m ω ↦ φ m * δ.liftKaehlerDifferential ω)
      (fun _ _ _ ↦ by rw [map_add, add_mul]) (fun a m ω ↦ by rw [map_smul]; exact mul_assoc _ _ _)
      (fun _ _ _ ↦ by rw [map_add, mul_add])
      (fun a m ω ↦ by
        rw [map_smul]; change φ m * (evalZero p a * _) = evalZero p a * (φ m * _); ring))
  have hφg : φ g = 1 :=
    (evalZero_eq_of_mul_pow p (by rw [← hch, mul_one])).trans (map_one (evalZero p))
  have h1 := congrArg ψ hleib
  rw [map_zero, TensorProduct.lift.tmul, LinearMap.mk₂_apply, hφg, one_mul,
    Derivation.liftKaehlerDifferential_comp_D] at h1
  exact one_ne_zero ((by dsimp [δ]; rw [dualMap, genX, AdjoinRoot.liftAlgHom_root,
    DualNumber.eps, TrivSqZeroExt.snd_inr] : δ (genX p) = 1) ▸ h1)
end
end TauCeti.Examples.NonSmoothKernel
