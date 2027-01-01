/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Injective.Dual
import TauCeti.Algebra.Module.Injective.DivisionRing
import TauCeti.Algebra.Module.Injective.SelfInjective
import TauCeti.Algebra.Module.Opposite
import TauCeti.Logic.Small.Opposite
public import TauCeti.LinearAlgebra.Dual.RightAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Finiteness.Small

/-!
# Linear duality exchanges projective and injective modules

For an algebra `A` over a commutative ring `k` and an injective `k`-module `E`, the functor
`Hom_k(-, E)` sends projective right modules to injective left modules. If moreover `E` is a
cogenerator for which `A` is reflexive, it also sends injective right modules to projective left
modules, as soon as the dual is finitely generated. These are the projective and injective terms
used when dualizing finite module presentations. Taking `E = k` over a field gives linear duality
over a finite-dimensional algebra.

When moreover `A` and a finitely generated right module `N` are reflexive for `Hom_k(-, E)`, the
converse also holds: the left dual is injective exactly when `N` is projective.

As an application, a principal left ideal `A e` of a finite-dimensional algebra is injective when
some nonzero `z = f z = z e` is a multiple of every nonzero element of `A e` and of `f A`
(`TauCeti.moduleInjective_span_singleton_of_forall_exists_mul_eq`).

The left action on a dual is specified by a linear equivalence and the identity
`e (a • q) x = e q (op a • x)`. This follows the convention of
`TauCeti.LinearAlgebra.Dual.RightAction`, avoiding a second global action on every linear dual.
The statements allow independent universes for the field, algebra, and modules.

## References

* M. Auslander, I. Reiten, S. Smalø, *Representation Theory of Artin Algebras*, Sections I.3
  and I.5.

The projective-dual argument uses the existing injectivity of the dual regular module.
The injective-dual argument generalizes the transposed free-presentation proof previously in
`TauCeti.Algebra.Module.Injective.FiniteDimensional`.
-/

public section

open TauCeti

namespace LinearEquiv

universe u v w z t

section General

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
  {N : Type w} [AddCommGroup N] [Module Aᵐᵒᵖ N] [Module k N] [IsScalarTower k Aᵐᵒᵖ N]
  {Q : Type z} [AddCommGroup Q] [Module A Q] [Module k Q]
  {E : Type t} [AddCommGroup E] [Module k E]

/-- For an injective `k`-module `E`, the module `Hom_k(N, E)` of a projective right module `N` is an
injective left module, with the action given by precomposition. The algebra need not be finite over
`k`. -/
theorem moduleInjective_of_dual_projective [Small.{t} k] [Module.Injective k E]
    (e : Q ≃ₗ[k] (N →ₗ[k] E))
    (he : ∀ (a : A) (q : Q) (x : N), e (a • q) x = e q (MulOpposite.op a • x))
    [Module.Projective Aᵐᵒᵖ N] : Module.Injective A Q := by
  classical
  obtain ⟨g, hfg⟩ := Module.projective_def'.1 (inferInstance : Module.Projective Aᵐᵒᵖ N)
  let f : (N →₀ Aᵐᵒᵖ) →ₗ[Aᵐᵒᵖ] N := Finsupp.linearCombination Aᵐᵒᵖ id
  -- The module `Hom_k(A, E)`, with its left action through right multiplication.
  let : Module A (A →ₗ[k] E) := Module.compHom _ (linearMapRightAction k A E)
  have hsmul (a : A) (φ : A →ₗ[k] E) (x : A) : (a • φ) x = φ (x * a) :=
    (linearMapRightAction_apply_apply k A E a φ x).trans (by rw [op_smul_eq_mul])
  let : Module.Injective A (A →ₗ[k] E) :=
    (LinearEquiv.refl k _).moduleInjective_of_dual_regular hsmul
  let : Module.Injective A (N → A →ₗ[k] E) := Module.Injective.pi A _
  -- Dualize the splitting of `N` off a free right module.
  let s : Q →ₗ[A] (N → A →ₗ[k] E) :=
    { toFun := fun q i ↦ (e q).comp ((f.restrictScalars k).comp
        ((Finsupp.lsingle i : Aᵐᵒᵖ →ₗ[k] N →₀ Aᵐᵒᵖ).comp
          (MulOpposite.opLinearEquiv k).toLinearMap))
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun a q ↦ by
        ext i x
        simp only [LinearMap.coe_comp, LinearMap.coe_restrictScalars, Finsupp.lsingle_apply,
          LinearEquiv.coe_toLinearMap, MulOpposite.coe_opLinearEquiv, Function.comp_apply,
          RingHom.id_apply, Pi.smul_apply, he, hsmul]
        rw [← f.map_smul, Finsupp.smul_single, smul_eq_mul, ← MulOpposite.op_mul] }
  let r : (N → A →ₗ[k] E) →ₗ[A] Q :=
    { toFun := fun φ ↦ e.symm
        { toFun := fun x ↦ (g x).sum fun i c ↦ φ i c.unop
          map_add' := fun _ _ ↦ by simp [Finsupp.sum_add_index']
          map_smul' := fun _ _ ↦ by
            simp [Finsupp.sum_smul_index']
            simp only [Finsupp.sum, Finset.smul_sum] }
      map_add' := fun _ _ ↦ by apply e.injective; ext; simp [Finsupp.sum_add]
      map_smul' := fun a φ ↦ by
        apply e.injective
        ext x
        simp [he, hsmul, Finsupp.sum_smul_index'] }
  apply Module.Baer.injective
  apply (Module.Baer.of_injective
    (inferInstance : Module.Injective A (N → A →ₗ[k] E))).of_leftInverse s r
  intro q
  apply e.injective
  ext x
  have hx := LinearMap.congr_fun hfg x
  have hf : (g x).sum (fun i c ↦ f (Finsupp.single i c)) = x := by
    rw [← map_finsuppSum, Finsupp.sum_single]
    exact hx
  simpa [s, r, map_finsuppSum] using congr(e q $hf)

/-- The transposed free presentation of `Q` embeds `N` into `Hom_k(A, E)ⁿ`; a splitting of this
embedding, which exists since `N` is injective, makes `Q` a direct summand of `Aⁿ`. -/
private theorem projective_of_injective_transpose [Small.{w} A]
    [Module.Injective Aᵐᵒᵖ N] [Module Aᵐᵒᵖ (A →ₗ[k] E)]
    (hsmul : ∀ (c : Aᵐᵒᵖ) (ψ : A →ₗ[k] E) (x : A), (c • ψ) x = ψ (c.unop * x))
    (e : Q ≃ₗ[k] (N →ₗ[k] E))
    (he : ∀ (a : A) (q : Q) (x : N), e (a • q) x = e q (MulOpposite.op a • x))
    (hA : Function.Bijective (LinearMap.applyₗ : A →ₗ[k] (A →ₗ[k] E) →ₗ[k] E))
    (hN : Function.Injective (LinearMap.applyₗ : N →ₗ[k] (N →ₗ[k] E) →ₗ[k] E))
    {n : ℕ} (b : Fin n → Q) (hb : Submodule.span A (Set.range b) = ⊤)
    (j : N →ₗ[Aᵐᵒᵖ] (Fin n → A →ₗ[k] E))
    (hj_apply : ∀ (x : N) (y : A) (i : Fin n), j x i y = e (b i) (MulOpposite.op y • x)) :
    Module.Projective A Q := by
  -- The free presentation `p : Aⁿ → Q` given by the generators `b` of `Q`.
  let p : (Fin n → A) →ₗ[A] Q := Fintype.linearCombination A b
  have hp (a : Fin n → A) : p a = ∑ i, a i • b i := Fintype.linearCombination_apply A b a
  have hpj (a : Fin n → A) (x : N) : e (p a) x = ∑ i, j x i (a i) := by
    simp [hp, he, hj_apply]
  have hpsurj : Function.Surjective p := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hb]
  have hj : Function.Injective j := by
    refine (injective_iff_map_eq_zero j).2 fun x hx ↦ hN (LinearMap.ext fun φ ↦ ?_)
    obtain ⟨a, ha⟩ := hpsurj (e.symm φ)
    have h : e (p a) x = 0 := by simp [hpj, hx]
    rw [ha, e.apply_symm_apply] at h
    simpa using h
  -- Injectivity of the right module splits the transposed free presentation.
  obtain ⟨r, hr⟩ := Module.Injective.extension_property Aᵐᵒᵖ N _ _ j hj LinearMap.id
  have hrj (x : N) : r (j x) = x := LinearMap.congr_fun hr x
  have hr_smul (c : k) (v : Fin n → A →ₗ[k] E) : r (c • v) = c • r v := by
    have hv : c • v = MulOpposite.op (algebraMap k A c) • v := by
      ext i x
      simp [hsmul, ← Algebra.smul_def]
    rw [hv, r.map_smul, ← MulOpposite.algebraMap_apply, IsScalarTower.algebraMap_smul]
  let rk : (Fin n → A →ₗ[k] E) →ₗ[k] N :=
    { toFun := r
      map_add' := r.map_add
      map_smul' := hr_smul }
  -- The transpose of the splitting is a section `s` of `p`.
  let evA := LinearEquiv.ofBijective _ hA
  let s₀ (q : Q) (i : Fin n) : A :=
    evA.symm ((e q).comp (rk.comp (LinearMap.single k (fun _ ↦ A →ₗ[k] E) i)))
  have hs₀ (q : Q) (i : Fin n) (ψ : A →ₗ[k] E) : ψ (s₀ q i) = e q (r (Pi.single i ψ)) :=
    LinearMap.congr_fun (evA.apply_symm_apply
      ((e q).comp (rk.comp (LinearMap.single k (fun _ ↦ A →ₗ[k] E) i)))) ψ
  have hs₀_eq {q : Q} {i : Fin n} {y : A}
      (h : ∀ ψ : A →ₗ[k] E, ψ y = e q (r (Pi.single i ψ))) : s₀ q i = y :=
    hA.1 (LinearMap.ext fun ψ ↦ by simp [hs₀, h])
  let s : Q →ₗ[A] (Fin n → A) :=
    { toFun := s₀
      map_add' := fun q q' ↦ by
        ext i
        exact hs₀_eq fun ψ ↦ by simp [hs₀]
      map_smul' := fun a q ↦ by
        ext i
        refine hs₀_eq fun ψ ↦ ?_
        have hψ : ψ (a * s₀ q i) = (MulOpposite.op a • ψ) (s₀ q i) := (hsmul _ ψ _).symm
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, hψ, hs₀, he, Pi.single_smul',
          r.map_smul] }
  refine Module.Projective.of_split s p
    (LinearMap.ext fun q ↦ e.injective (LinearMap.ext fun x ↦ ?_))
  calc e (p (s q)) x = ∑ i, j x i (s₀ q i) := hpj _ x
    _ = e q (r (∑ i, Pi.single i (j x i))) := by simp [hs₀]
    _ = e q x := by rw [Finset.univ_sum_single, hrj]
    _ = e (LinearMap.id q) x := rfl

/-- If `E` cogenerates an injective right module `N` and `A` is reflexive for `Hom_k(-, E)`, then a
finitely generated left module `Q` identified with `Hom_k(N, E)` is projective, with the action
given by precomposition. -/
theorem moduleProjective_of_dual_injective_of_bijective [Module.Finite A Q]
    [Small.{w} A] [Module.Injective Aᵐᵒᵖ N] (e : Q ≃ₗ[k] (N →ₗ[k] E))
    (he : ∀ (a : A) (q : Q) (x : N), e (a • q) x = e q (MulOpposite.op a • x))
    (hA : Function.Bijective (LinearMap.applyₗ : A →ₗ[k] (A →ₗ[k] E) →ₗ[k] E))
    (hN : Function.Injective (LinearMap.applyₗ : N →ₗ[k] (N →ₗ[k] E) →ₗ[k] E)) :
    Module.Projective A Q := by
  -- The module `Hom_k(A, E)`, as a right module: `(ψ · c) x = ψ (c * x)`.
  let : Module Aᵐᵒᵖ (A →ₗ[k] E) := Module.compHom _ (linearMapOpAction k A E)
  have hsmul (c : Aᵐᵒᵖ) (ψ : A →ₗ[k] E) (x : A) : (c • ψ) x = ψ (c.unop * x) :=
    linearMapOpAction_apply_apply k A E c ψ x
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := A) (M := Q)
  -- Transpose the free presentation to an embedding of the right module `N`.
  let j : N →ₗ[Aᵐᵒᵖ] (Fin n → A →ₗ[k] E) :=
    { toFun := fun x i ↦ (e (b i)).comp
          (((LinearMap.toSpanSingleton Aᵐᵒᵖ N x).restrictScalars k).comp
            (MulOpposite.opLinearEquiv k).toLinearMap)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp [hsmul, mul_smul] }
  have hj_apply (x : N) (y : A) (i : Fin n) : j x i y = e (b i) (MulOpposite.op y • x) := rfl
  exact projective_of_injective_transpose hsmul e he hA hN b hb j hj_apply

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- If `A` and a finitely generated right module `N` are reflexive for `Hom_k(-, E)` and `E` is
injective, then `N` is projective exactly when the left module `Q` identified with `Hom_k(N, E)` is
injective, with the action given by precomposition. -/
theorem moduleInjective_iff_projective_of_dual_of_bijective [Small.{t} k] [Module.Injective k E]
    [Module.Finite Aᵐᵒᵖ N] [Small.{z} A] (e : Q ≃ₗ[k] (N →ₗ[k] E))
    (he : ∀ (a : A) (q : Q) (x : N), e (a • q) x = e q (MulOpposite.op a • x))
    (hA : Function.Bijective (LinearMap.applyₗ : Aᵐᵒᵖ →ₗ[k] (Aᵐᵒᵖ →ₗ[k] E) →ₗ[k] E))
    (hN : Function.Bijective (LinearMap.applyₗ : N →ₗ[k] (N →ₗ[k] E) →ₗ[k] E)) :
    Module.Injective A Q ↔ Module.Projective Aᵐᵒᵖ N := by
  refine ⟨fun hQ ↦ ?_, fun _ ↦ e.moduleInjective_of_dual_projective he⟩
  let := opOpModule A Q
  let : Module.Injective Aᵐᵒᵖᵐᵒᵖ Q :=
    Module.Injective.of_ringEquiv (RingEquiv.opOp A) (opOpSemilinearEquiv (A := A))
  -- Record the transported action explicitly before reversing the evaluation pairing.
  have hsmul (a : Aᵐᵒᵖ) (q : Q) : MulOpposite.op a • q = a.unop • q := (rfl)
  have := e.isScalarTower_of_linearMap he
  have : IsScalarTower k Aᵐᵒᵖᵐᵒᵖ Q := isScalarTower_opOpModule
  -- Reversing the pairing identifies `N` with `Hom_k(Q, E)`.
  let d : N ≃ₗ[k] (Q →ₗ[k] E) :=
    (LinearEquiv.ofBijective _ hN).trans (e.symm.arrowCongr (LinearEquiv.refl k E))
  have hd (x : N) (q : Q) : d x q = e q x := by simp [d]
  refine d.moduleProjective_of_dual_injective_of_bijective (A := Aᵐᵒᵖ) (fun a x q ↦ ?_) hA
    fun q q' h ↦ e.injective (LinearMap.ext fun x ↦ ?_)
  · simpa only [hd, hsmul, MulOpposite.op_unop] using (he a.unop q x).symm
  · exact (hd x q).symm.trans ((LinearMap.congr_fun h (d x)).trans (hd x q'))

end General

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  {N : Type w} [AddCommGroup N] [Module Aᵐᵒᵖ N] [Module k N] [IsScalarTower k Aᵐᵒᵖ N]
  {Q : Type z} [AddCommGroup Q] [Module A Q] [Module k Q]

/-- Over a finite-dimensional algebra, the linear dual of a finite-dimensional injective
right module is a projective left module, with the action given by precomposition. -/
theorem moduleProjective_of_dual_injective [FiniteDimensional k A] [FiniteDimensional k N]
    [Module.Injective Aᵐᵒᵖ N] (e : Q ≃ₗ[k] Module.Dual k N)
    (he : ∀ (a : A) (q : Q) (x : N), e (a • q) x = e q (MulOpposite.op a • x)) :
    Module.Projective A Q := by
  -- A trivial `N` has trivial dual `Q`; otherwise `k ↪ N` makes `k`, hence `A` and `Aᵐᵒᵖ`, small.
  rcases subsingleton_or_nontrivial N with hN | hN
  · have : Subsingleton Q := e.toEquiv.subsingleton_congr.2 inferInstance
    exact Module.Projective.of_basis (Module.Basis.empty (ι := Empty) (R := A) Q)
  obtain ⟨x, hx⟩ := exists_ne (0 : N)
  have : Small.{w} k := small_of_injective (f := fun c : k ↦ c • x) (smul_left_injective k hx)
  have : Small.{w} A := Module.Finite.small k A
  have : FiniteDimensional k Q := LinearEquiv.finiteDimensional e.symm
  have := e.isScalarTower_of_linearMap he
  have : Module.Finite A Q := Module.Finite.of_restrictScalars_finite k A Q
  exact e.moduleProjective_of_dual_injective_of_bijective he (Module.bijective_dual_eval k A)
    (Module.eval_apply_injective k)

/-- Over a finite-dimensional algebra, a finite-dimensional right module is projective
exactly when its left scalar dual is injective. The dual action is specified by the pairing. -/
theorem moduleInjective_iff_projective_of_dual [FiniteDimensional k A]
    [FiniteDimensional k N] [Small.{z} A]
    (e : Q ≃ₗ[k] Module.Dual k N)
    (he : ∀ (a : A) (q : Q) (x : N), e (a • q) x = e q (MulOpposite.op a • x)) :
    Module.Injective A Q ↔ Module.Projective Aᵐᵒᵖ N :=
  have : Module.Finite Aᵐᵒᵖ N := Module.Finite.of_restrictScalars_finite k Aᵐᵒᵖ N
  e.moduleInjective_iff_projective_of_dual_of_bijective he (Module.bijective_dual_eval k _)
    (Module.bijective_dual_eval k N)

end LinearEquiv

namespace TauCeti

section SpanSingleton

variable (k : Type*) {A : Type*} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
  {e f z : A}

include k

/-- If `f z = z ≠ 0` and every nonzero element of `f A` has `z` as a right multiple, then left
multiplication by `f` is bijective on `f A`, so `f A` is a direct summand of `A`. -/
private theorem projective_span_singleton_of_forall_exists_mul_eq (hfz : f * z = z) (hz : z ≠ 0)
    (hR : ∀ x ∈ Submodule.span Aᵐᵒᵖ {f}, x ≠ 0 → ∃ r : A, x * r = z) :
    Module.Projective Aᵐᵒᵖ (Submodule.span Aᵐᵒᵖ {f}) := by
  let R : Submodule Aᵐᵒᵖ A := Submodule.span Aᵐᵒᵖ {f}
  have : FiniteDimensional k R :=
    FiniteDimensional.of_injective (R.subtype.restrictScalars k) Subtype.val_injective
  have : Module.Projective Aᵐᵒᵖ A := .of_equiv (MulOpposite.opLinearEquiv Aᵐᵒᵖ (M := A)).symm
  let g : A →ₗ[Aᵐᵒᵖ] R := (LinearMap.mulLeft Aᵐᵒᵖ f).codRestrict R
    fun a ↦ Submodule.mem_span_singleton.mpr ⟨MulOpposite.op a, rfl⟩
  have hg (a : A) : (g a).val = f * a := rfl
  have hinj : Function.Injective (g ∘ₗ R.subtype) := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    by_contra hx0
    obtain ⟨r, hr⟩ := hR x.val x.property fun h ↦ hx0 (Subtype.ext h)
    have hfx : f * x.val = 0 := (hg x.val).symm.trans (congrArg Subtype.val hx)
    exact hz (by rw [← hfz, ← hr, ← mul_assoc, hfx, zero_mul])
  have hsurj : Function.Surjective ((g ∘ₗ R.subtype).restrictScalars k) :=
    LinearMap.injective_iff_surjective.mp hinj
  let φ := LinearEquiv.ofBijective (g ∘ₗ R.subtype) ⟨hinj, hsurj⟩
  exact .of_split (R.subtype ∘ₗ φ.symm.toLinearMap) g (LinearMap.ext φ.apply_symm_apply)

/-- **Injectivity from a common socle element.** Let `z = f z = z e` be a nonzero element of a
finite-dimensional algebra `A`. If `z` is a left multiple of every nonzero element of `A e` and a
right multiple of every nonzero element of `f A`, then the left ideal `A e` is injective: a linear
form which does not vanish at `z` makes multiplication a perfect pairing between `A e` and the
projective right ideal `f A`.

The pairing argument adapts Haruhisa Enomoto's formalization
`brick-accessibility-special-biserial` (`BrickAccessibility/StringQuotient/Projective.lean`). -/
theorem moduleInjective_span_singleton_of_forall_exists_mul_eq
    (hze : z * e = z) (hfz : f * z = z) (hz : z ≠ 0)
    (hL : ∀ x ∈ Ideal.span {e}, x ≠ 0 → ∃ r : A, r * x = z)
    (hR : ∀ x ∈ Submodule.span Aᵐᵒᵖ {f}, x ≠ 0 → ∃ r : A, x * r = z) :
    Module.Injective A (Ideal.span {e}) := by
  let L : Ideal A := Ideal.span {e}
  let R : Submodule Aᵐᵒᵖ A := Submodule.span Aᵐᵒᵖ {f}
  have : Module.Projective Aᵐᵒᵖ R :=
    projective_span_singleton_of_forall_exists_mul_eq k hfz hz hR
  have : FiniteDimensional k L :=
    FiniteDimensional.of_injective (L.subtype.restrictScalars k) Subtype.val_injective
  obtain ⟨ξ, hξ⟩ := Module.Projective.exists_dual_ne_zero k hz
  let Φ : L →ₗ[k] Module.Dual k R := LinearMap.mk₂ k (fun w x ↦ ξ (x.val * w.val))
    (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp)
  have hΦ (w : L) (x : R) : Φ w x = ξ (x.val * w.val) := LinearMap.mk₂_apply ..
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).mpr fun w hw ↦ ?_
    by_contra hw0
    obtain ⟨r, hr⟩ := hL w.val w.property fun h ↦ hw0 (Subtype.ext h)
    have h0 := LinearMap.congr_fun hw ⟨f * r, Submodule.mem_span_singleton.mpr
      ⟨MulOpposite.op r, rfl⟩⟩
    rw [hΦ, mul_assoc, hr, hfz] at h0
    exact hξ h0
  have hflip : Function.Injective Φ.flip := by
    refine (injective_iff_map_eq_zero Φ.flip).mpr fun x hx ↦ ?_
    by_contra hx0
    obtain ⟨r, hr⟩ := hR x.val x.property fun h ↦ hx0 (Subtype.ext h)
    have h0 := LinearMap.congr_fun hx ⟨r * e, Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩⟩
    rw [LinearMap.flip_apply, hΦ, ← mul_assoc, hr, hze] at h0
    exact hξ h0
  have hbij : Function.Bijective Φ := ⟨hinj, Φ.flip_injective_iff₁.mp hflip⟩
  exact (LinearEquiv.ofBijective Φ hbij).moduleInjective_of_dual_projective fun a w x ↦ by
    simp only [LinearEquiv.ofBijective_apply, hΦ, Submodule.coe_smul, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_assoc]

end SpanSingleton

end TauCeti
