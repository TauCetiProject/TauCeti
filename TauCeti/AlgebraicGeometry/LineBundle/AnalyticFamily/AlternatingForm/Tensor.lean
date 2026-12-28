/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.AnalyticFamily.AlternatingForm
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.AlgebraicGeometry.LineBundle.AnalyticFamily.AlternatingForm.Sections
import TauCeti.AlgebraicGeometry.LineBundle.AnalyticFamily.Sections
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

/-!
# The alternating form of a tensor product of line bundles

Let `e : V → A(ℂ)` be a uniformisation of the complex points of a group scheme `A`, with kernel `L`.
The form on `L` attached to a line bundle on `A`
(`TauCeti.SchemePointTopology.IsUniformization.lineBundleForm`) is additive in tensor products: the
products `T₁.value s z * T₂.value t z` of the values of sections of `M` and `N` are, up to one
factor for each `z`, the values of the sections `s ⊗ t` of `M ⊗ N`, and the factors of automorphy
are multiplied. Hence the form is a homomorphism from the group of isomorphism classes of line
bundles to the group of integral bilinear forms on `L`.

## Main definitions

* `TauCeti.SchemePointTopology.IsUniformization.lineBundleClassForm`: the form of a line bundle as a
  homomorphism on the group of line bundle classes.

## Main results

* `TauCeti.SchemePointTopology.IsUniformization.lineBundleForm_tensorObj`: the form of `M ⊗ N` is
  the sum of the forms.
* `TauCeti.SchemePointTopology.IsUniformization.lineBundleForm_dual`: the form of the dual is the
  negative of the form.
* `TauCeti.SchemePointTopology.IsUniformization.lineBundleForm_tensorPow`: the form of a tensor
  power.

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, §§2.1, 4.1.
* D. Mumford, *Abelian Varieties*, §2.
-/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing MonoidalCategory Multiplicative
open TauCeti.AlgebraicGeometry TauCeti.AutomorphicBundles

namespace TauCeti.SchemePointTopology

/-- Around every point, two line bundles have nowhere vanishing sections over a common open. -/
private theorem exists_nonvanishingLocus_eq_and_eq {X : Scheme.{0}} (M N : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N] (x : X) :
    ∃ (O : X.Opens) (σ : Γ(M, O)) (τ : Γ(N, O)), x ∈ O ∧ M.nonvanishingLocus σ = O ∧
      N.nonvanishingLocus τ = O := by
  obtain ⟨O₁, t₁, h₁⟩ := Scheme.Modules.exists_mem_trivialization M x
  obtain ⟨O₂, t₂, h₂⟩ := Scheme.Modules.exists_mem_trivialization N x
  let i : O₁ ⊓ O₂ ⟶ O₁ := homOfLE inf_le_left
  let j : O₁ ⊓ O₂ ⟶ O₂ := homOfLE inf_le_right
  exact ⟨O₁ ⊓ O₂, M.presheaf.map i.op (Scheme.Modules.trivializationGenerator M t₁),
    N.presheaf.map j.op (Scheme.Modules.trivializationGenerator N t₂), ⟨h₁, h₂⟩,
    Scheme.Modules.nonvanishingLocus_map_eq i
      (Scheme.Modules.nonvanishingLocus_trivializationGenerator t₁),
    Scheme.Modules.nonvanishingLocus_map_eq j
      (Scheme.Modules.nonvanishingLocus_trivializationGenerator t₂)⟩

namespace AnalyticTrivialization

variable {k : Type} [CommRing k] [Algebra k ℂ] {X : Scheme.{0}} {f : X ⟶ Spec (.of k)}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {φ : V → Points (R := ℂ) f}
  {M N : X.Modules} [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]

/-- **Values of products of sections.** For holomorphic trivializations `T₁` of `M`, `T₂` of `N` and
`T` of `M ⊗ N` along `φ` and every parameter `z`, the values at `z` of the products `s ⊗ t` of
sections defined at `φ z` are one multiple of the products of the values of `s` and `t`. -/
theorem exists_value_tmulRight_eq_mul (T : AnalyticTrivialization (M ⊗ N) φ)
    (T₁ : AnalyticTrivialization M φ) (T₂ : AnalyticTrivialization N φ) (z : V) :
    ∃ c : ℂ, ∀ {U : X.Opens} (s : Γ(M, U)) (t : Γ(N, U)), (φ z).val (closedPoint ℂ) ∈ U →
      T.value (Scheme.Modules.tmulRight M t s) z = c * (T₁.value s z * T₂.value t z) := by
  obtain ⟨O, σ, τ, hO, hσ, hτ⟩ :=
    exists_nonvanishingLocus_eq_and_eq M N ((φ z).val (closedPoint ℂ))
  have hσ₀ : T₁.value σ z ≠ 0 :=
    T₁.value_ne_zero_of_mem_nonvanishingLocus σ (by rw [hσ]; exact hO)
  have hτ₀ : T₂.value τ z ≠ 0 :=
    T₂.value_ne_zero_of_mem_nonvanishingLocus τ (by rw [hτ]; exact hO)
  refine ⟨T.value (Scheme.Modules.tmulRight M τ σ) z / (T₁.value σ z * T₂.value τ z),
    fun {U} s t hU ↦ ?_⟩
  let i : U ⊓ O ⟶ U := homOfLE inf_le_left
  let j : U ⊓ O ⟶ O := homOfLE inf_le_right
  have hW : (φ z).val (closedPoint ℂ) ∈ U ⊓ O := ⟨hU, hO⟩
  -- Near `φ z`, the sections `s` and `t` are multiples of `σ` and `τ`.
  obtain ⟨r, hr⟩ := Scheme.Modules.exists_smul_map_eq_of_le_nonvanishingLocus
    (s := σ) (inf_le_right.trans hσ.ge) j (M.presheaf.map i.op s)
  obtain ⟨r', hr'⟩ := Scheme.Modules.exists_smul_map_eq_of_le_nonvanishingLocus
    (s := τ) (inf_le_right.trans hτ.ge) j (N.presheaf.map i.op t)
  have e₁ : T₁.value s z = (φ z).val.sectionValue r * T₁.value σ z := by
    rw [← T₁.value_res i s hW, ← hr, T₁.value_smul, T₁.value_res j σ hW]
  have e₂ : T₂.value t z = (φ z).val.sectionValue r' * T₂.value τ z := by
    rw [← T₂.value_res i t hW, ← hr', T₂.value_smul, T₂.value_res j τ hW]
  have e₃ : T.value (Scheme.Modules.tmulRight M t s) z = (φ z).val.sectionValue r' *
      ((φ z).val.sectionValue r * T.value (Scheme.Modules.tmulRight M τ σ) z) := by
    rw [← T.value_res i _ hW, Scheme.Modules.map_tmulRight, ← hr, ← hr',
      Scheme.Modules.tmulRight_smul, LinearMap.map_smul, T.value_smul, T.value_smul,
      ← Scheme.Modules.map_tmulRight, T.value_res j _ hW]
  rw [e₁, e₂, e₃, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hσ₀ hτ₀)]
  ring

end AnalyticTrivialization

namespace IsUniformization

variable {k : Type} [CommRing k] [Algebra k ℂ] {A : Over (Spec (.of k))} [GrpObj A]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {e : V →+ Additive (Points (R := ℂ) A.hom)} {L : Submodule ℤ V}
  (h : IsUniformization e) (hL : e.ker = L.toAddSubgroup)

/-- **The form of a tensor product of line bundles is the sum of their forms.** -/
theorem lineBundleForm_tensorObj (M N : A.left.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible A.left M]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible A.left N] :
    h.lineBundleForm hL (M ⊗ N) = h.lineBundleForm hL M + h.lineBundleForm hL N := by
  obtain ⟨T₁, J₁, hJ₁, hT₁, hE₁⟩ := h.exists_lineBundleForm_eq_alternatingForm hL M
  obtain ⟨T₂, J₂, hJ₂, hT₂, hE₂⟩ := h.exists_lineBundleForm_eq_alternatingForm hL N
  obtain ⟨T⟩ := nonempty_analyticTrivialization (M ⊗ N) h.isAnalyticFamilyAt_toMul
  have hJ (g : Multiplicative L) : Differentiable ℂ fun z ↦ ((J₁ * J₂) g z : ℂ) := by
    simp only [AutomorphyFactor.mul_apply, Units.val_mul]
    exact (hJ₁ g).mul (hJ₂ g)
  rw [hE₁, hE₂, ← AutomorphyFactor.alternatingForm_mul _ _ fun g ↦ (hJ g).continuous]
  -- Compute on the products `s ⊗ t` of all sections of `M` and `N` over a common open.
  refine h.lineBundleForm_eq_alternatingForm_of_family hL T
    (ι := Σ U : A.left.Opens, Γ(M, U) × Γ(N, U)) (U := fun p ↦ p.1)
    (fun p ↦ Scheme.Modules.tmulRight M p.2.2 p.2.1)
    (w := fun p z ↦ T₁.value p.2.1 z * T₂.value p.2.2 z)
    (fun p z hz ↦ (T₁.analyticAt_value p.2.1 hz).mul (T₂.analyticAt_value p.2.2 hz))
    (fun z ↦ ?_) (fun z ↦ ?_) hJ fun l p z _ ↦ ?_
  · obtain ⟨O, σ, τ, hO, hσ, hτ⟩ :=
      exists_nonvanishingLocus_eq_and_eq M N ((e z).toMul.val (closedPoint ℂ))
    refine ⟨⟨O, σ, τ⟩, ?_⟩
    rw [Scheme.Modules.nonvanishingLocus_tmulRight, hσ, hτ, inf_idem]
    exact hO
  · obtain ⟨c, hc⟩ := T.exists_value_tmulRight_eq_mul T₁ T₂ z
    exact ⟨c, fun p hp ↦ hc p.2.1 p.2.2 hp⟩
  · change T₁.value p.2.1 (z + l) * T₂.value p.2.2 (z + l) =
      ((J₁ * J₂) (ofAdd l) z : ℂ) * (T₁.value p.2.1 z * T₂.value p.2.2 z)
    rw [hT₁, hT₂, AutomorphyFactor.mul_apply, Units.val_mul]
    ring

/-- **The form of a tensor power** of a line bundle is the multiple of the form. -/
theorem lineBundleForm_tensorPow (M : A.left.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible A.left M] (n : ℕ) :
    h.lineBundleForm hL (TauCeti.tensorPow M n) = n • h.lineBundleForm hL M := by
  induction n with
  | zero =>
    rw [zero_nsmul]
    -- The zeroth tensor power is the structure sheaf by definition.
    exact h.lineBundleForm_unit hL
  | succ n ih =>
    rw [succ_nsmul', ← ih]
    exact h.lineBundleForm_tensorObj hL M (TauCeti.tensorPow M n)

/-- **The form of a line bundle as a homomorphism** from the group of isomorphism classes of line
bundles on `A`, written additively, to the integral bilinear forms on `L`. -/
noncomputable def lineBundleClassForm :
    Additive (LineBundleClass A.left) →+ LinearMap.BilinForm ℤ L :=
  AddMonoidHom.mk' (fun c ↦ LineBundleClass.lift (fun N ↦ h.lineBundleForm hL N.obj)
    (fun _ _ ⟨i⟩ ↦ h.lineBundleForm_eq_of_iso hL i) c.toMul) fun c d ↦ by
      obtain ⟨N, hN⟩ := LineBundleClass.mk_surjective c.toMul
      obtain ⟨N', hN'⟩ := LineBundleClass.mk_surjective d.toMul
      simp only [toMul_add]
      rw [← hN, ← hN', ← LineBundleClass.mk_tensorProduct, LineBundleClass.lift_mk,
        LineBundleClass.lift_mk, LineBundleClass.lift_mk,
        h.lineBundleForm_eq_of_iso hL (InvertibleSheaf.tensorProductObjIso N N'),
        h.lineBundleForm_tensorObj hL]

/-- The homomorphism `lineBundleClassForm` sends the class of a line bundle to its form. -/
@[simp]
theorem lineBundleClassForm_ofMul_mk (N : InvertibleSheaf A.left) :
    h.lineBundleClassForm hL (.ofMul (.mk N)) = h.lineBundleForm hL N.obj :=
  LineBundleClass.lift_mk N

/-- **The form of the dual line bundle** is the negative of the form. -/
theorem lineBundleForm_dual (N : InvertibleSheaf A.left) :
    h.lineBundleForm hL (InvertibleSheaf.dual N).obj = -h.lineBundleForm hL N.obj := by
  rw [← lineBundleClassForm_ofMul_mk, ← LineBundleClass.inv_mk, ofMul_inv, map_neg,
    lineBundleClassForm_ofMul_mk]

end IsUniformization

end TauCeti.SchemePointTopology
