/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.LinearAlgebra.BilinearMap.Saturation
import TauCeti.LinearAlgebra.Dimension.Localization
import TauCeti.RingTheory.Ideal.GoingUp

/-!
# The universal property of the double dual

If the dual of `M` is reflexive, every map from `M` to a reflexive module extends uniquely
across evaluation `M → M**`. The extension is the double dual of the map followed by inverse
evaluation in the target. Thus, whenever duals are reflexive, double dualization is a
reflection into reflexive modules. The statement does not require evaluation on `M` to be
injective; torsion may be killed by it.

On the other hand, evaluation `M → M**` is injective if and only if `Module.Dual R M` separates
nonzero points of `M` (`TauCeti.Module.Dual.injective_eval_iff`), and over any integral domain `R`
this holds for every finitely generated torsion-free `R`-module
(`TauCeti.Module.Dual.injective_eval_of_finite`), obtained by clearing denominators of a
`FractionRing R`-linear functional on the localized module across a finite generating set.
Applied to a domain quotient `S ⧸ q` with `q` lying over `0`, this gives every finite algebra `S`
with injective structure map over an integral domain `R` an `R`-linear functional `S → R` that is
nonzero at `1` (`TauCeti.exists_linearMap_map_one_ne_zero_of_injective`).
Combined with base change to `k`, the same separation property shows that along a ring
homomorphism `f : S →+* k` compatible with `[Algebra S k]` (`algebraMap S k = f`), for a finite
`S`-module `M`, the existence of a nonzero `S`-linear functional `M →ₗ[S] FractionRing k` implies
the existence of a nonzero `f`-semilinear functional `M →ₛₗ[f] k`
(`RingHom.exists_semilinearMap_ne_zero_of_fractionRing`).

## Main declarations

* `TauCeti.Module.Dual.vectorOfPairings`: the vector of a projective module with prescribed pairings
  with all functionals, when there is one. `TauCeti.Module.Dual.vectorOfPairings_eq_iff` says that
  the pairings determine it.
* `TauCeti.Module.Dual.injective_eval_iff`: `Module.Dual.eval R M` is injective if and only if every
  nonzero element of `M` is not killed by some `R`-linear functional.
* `TauCeti.Module.Dual.exists_linearMap_fractionRing_ne_zero`: over an integral domain `R`, the
  linear maps into the fraction field separate the points of every torsion-free module.
* `TauCeti.Module.Dual.injective_eval_of_finite`: over any integral domain `R`, a finitely
  generated torsion-free `R`-module has injective double-dual evaluation.
* `Submodule.isReflexive_dualCoannihilator`: over an integral domain, the submodule of a finitely
  generated reflexive module on which given functionals vanish is reflexive.
* `Submodule.isTorsion_quotient_of_forall_dual_eq_zero`: over an integral domain, if `P ⧸ L` is
  finite and every functional on `P` vanishing on `L` is zero, then `P ⧸ L` is torsion.
* `TauCeti.exists_linearMap_map_one_ne_zero_of_injective`: a finite algebra with injective
  structure map over an integral domain has a functional to the base that is nonzero at `1`.
* `TauCeti.Module.Dual.surjective_eval_iff_finiteDimensional`: over a field, double-dual evaluation
  is surjective exactly in finite dimension.
* `RingHom.exists_semilinearMap_ne_zero_of_fractionRing`: for `f : S →+* k` into an integral domain
  `k` compatible with `[Algebra S k]` (`algebraMap S k = f`) on a finite `S`-module `M`, the
  existence of a nonzero `S`-linear functional `M →ₗ[S] FractionRing k` implies the existence of a
  nonzero `f`-semilinear functional into `k`.
* `TauCeti.Module.Dual.evalHomEquiv`: precomposition with evaluation is a linear equivalence on maps
  to a reflexive target, provided the dual of the source is reflexive.
-/

public section

open Module Module.Dual

/-- **The submodule on which given functionals vanish is reflexive**, for a finitely generated
reflexive module over a domain. The domain need not be Noetherian. -/
theorem Submodule.isReflexive_dualCoannihilator {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [IsReflexive R M]
    (W : Submodule R (Dual R M)) : IsReflexive R W.dualCoannihilator := by
  refine ⟨fun x y h ↦ Subtype.ext ((bijective_dual_eval R M).injective (LinearMap.ext fun f ↦ by
    simpa using LinearMap.congr_fun h (f ∘ₗ W.dualCoannihilator.subtype))), fun φ ↦ ?_⟩
  obtain ⟨x, hx⟩ := (bijective_dual_eval R M).surjective (φ ∘ₗ W.dualCoannihilator.dualRestrict)
  have hx (f : Dual R M) : f x = φ (W.dualCoannihilator.dualRestrict f) := by
    simpa using LinearMap.congr_fun hx f
  have hxW : x ∈ W.dualCoannihilator := (Submodule.mem_dualCoannihilator _).mpr fun f hf ↦ by
    rw [hx, show W.dualCoannihilator.dualRestrict f = 0 by
      ext y
      simpa using (Submodule.mem_dualCoannihilator _).mp y.property f hf, map_zero]
  refine ⟨⟨x, hxW⟩, LinearMap.ext fun g ↦ ?_⟩
  -- a nonzero multiple of `g` extends to `M`, because finitely many functionals separate `M`
  obtain ⟨n, j, hj⟩ := Module.Finite.exists_injective_linearMap_pi_of_isTorsionFree R M
  obtain ⟨m, hm, hmg⟩ := (LinearMap.id : Dual R W.dualCoannihilator →ₗ[R]
      Dual R W.dualCoannihilator).exists_smul_mem_span_range_of_forall_eq_zero
    (v := fun a ↦ W.dualCoannihilator.dualRestrict (LinearMap.proj a ∘ₗ j)) Function.injective_id
    (x := g) fun y hy ↦ by
      rw [show y = 0 from Subtype.ext (hj (by ext a; simpa using hy a)), map_zero]
  obtain ⟨f, hf⟩ : m • g ∈ LinearMap.range W.dualCoannihilator.dualRestrict :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a ↦ LinearMap.mem_range_self _ _) hmg
  refine mul_left_cancel₀ hm ?_
  calc m * g ⟨x, hxW⟩ = f x := by simpa using (LinearMap.congr_fun hf ⟨x, hxW⟩).symm
    _ = m * φ g := by rw [hx, hf, map_smul, smul_eq_mul]

namespace TauCeti.Module.Dual

/-- Over a field, evaluation into the algebraic bidual is surjective exactly in finite dimension.
The converse to finite-dimensional reflexivity is `Module.instFiniteDimensionalOfIsReflexive`. -/
theorem surjective_eval_iff_finiteDimensional (k V : Type*) [Field k] [AddCommGroup V]
    [Module k V] : Function.Surjective (eval k V) ↔ FiniteDimensional k V := by
  refine ⟨fun hs ↦ ?_, fun _ ↦ (bijective_dual_eval k V).2⟩
  let _ : IsReflexive k V := ⟨eval_apply_injective k, hs⟩
  exact instFiniteDimensionalOfIsReflexive k V

section VectorOfPairings

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {Φ : Module.Dual R M → R}

/-- **The vector with prescribed pairings**: a vector `u` with `f u = Φ f` for every functional `f`,
if there is one. In a projective module it is unique,
`TauCeti.Module.Dual.vectorOfPairings_eq_iff`. -/
noncomputable def vectorOfPairings (h : ∃ u : M, ∀ f : Module.Dual R M, f u = Φ f) : M :=
  h.choose

@[simp]
theorem apply_vectorOfPairings (h : ∃ u : M, ∀ f : Module.Dual R M, f u = Φ f)
    (f : Module.Dual R M) : f (vectorOfPairings h) = Φ f :=
  h.choose_spec f

/-- A vector of a projective module is determined by its pairings with all functionals. -/
theorem vectorOfPairings_eq_iff [Module.Projective R M]
    (h : ∃ u : M, ∀ f : Module.Dual R M, f u = Φ f) {u : M} :
    vectorOfPairings h = u ↔ ∀ f : Module.Dual R M, f u = Φ f := by
  refine ⟨?_, fun hu ↦ eval_apply_injective R <| LinearMap.ext fun f ↦ ?_⟩
  · rintro rfl
    exact apply_vectorOfPairings h
  · rw [eval_apply, eval_apply, apply_vectorOfPairings, hu]

end VectorOfPairings

/-- The canonical evaluation map `Module.Dual.eval R M` into the double dual is injective if and
only if `Module.Dual R M` separates nonzero points of `M`. -/
theorem injective_eval_iff {R : Type*} {M : Type*} [CommSemiring R] [AddCommGroup M]
    [Module R M] :
    Function.Injective (Module.Dual.eval R M) ↔
      ∀ x : M, x ≠ 0 → ∃ φ : Module.Dual R M, φ x ≠ 0 := by
  rw [injective_iff_map_eq_zero]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · by_contra! hall
    exact hx (h x (LinearMap.ext hall))
  · by_contra hx0
    obtain ⟨φ, hφ⟩ := h x hx0
    exact hφ (by simpa using LinearMap.congr_fun hx φ)

/-- **Functionals with values in the fraction field separate points.** Over an integral domain `R`,
a nonzero element of a torsion-free module is not killed by some `R`-linear map into the fraction
field. No finiteness is assumed. -/
theorem exists_linearMap_fractionRing_ne_zero {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M] {x : M} (hx : x ≠ 0) :
    ∃ l : M →ₗ[R] FractionRing R, l x ≠ 0 := by
  let f := LocalizedModule.mkLinearMap (nonZeroDivisors R) M
  have hf : Function.Injective f :=
    (IsLocalizedModule.injective_iff_isRegular (nonZeroDivisors R) f).mpr fun c ↦
      (IsRegular.of_ne_zero (nonZeroDivisors.ne_zero c.property)).isSMulRegular
  obtain ⟨ψ, hψ⟩ :=
    Module.Projective.exists_dual_ne_zero (FractionRing R) ((map_ne_zero_iff f hf).mpr hx)
  exact ⟨(ψ.restrictScalars R).comp f, hψ⟩

/-- Over an integral domain `R`, `Module.Dual.eval R M` is injective for any finitely generated
torsion-free `R`-module `M` (without requiring `IsNoetherianRing R`). -/
theorem injective_eval_of_finite {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] [Module.IsTorsionFree R M] :
    Function.Injective (Module.Dual.eval R M) := by
  classical
  let K := FractionRing R
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  refine injective_eval_iff.mpr fun x hx ↦ ?_
  obtain ⟨l, hlx⟩ := exists_linearMap_fractionRing_ne_zero (R := R) hx
  obtain ⟨d, hd⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) (fun y : s ↦ l y.val)
  have hmem : ∀ m : M, (d : R) • l m ∈ LinearMap.range (Algebra.linearMap R K) := by
    suffices ⊤ ≤ (LinearMap.range (Algebra.linearMap R K)).comap
        ((d : R) • l) from fun m ↦ this trivial
    rw [← hs, Submodule.span_le]
    exact fun m hm ↦ hd ⟨m, hm⟩
  let φ : Module.Dual R M :=
    ((d : R) • l).codRestrictOfInjective
      (Algebra.linearMap R K) (IsFractionRing.injective R K) hmem
  refine ⟨φ, fun hφ0 ↦ ?_⟩
  have hmap : algebraMap R K (φ x) = algebraMap R K (d : R) * l x := by
    simpa [φ, Algebra.smul_def] using
      LinearMap.codRestrictOfInjective_comp_apply ((d : R) • l)
        (Algebra.linearMap R K) (IsFractionRing.injective R K) hmem x
  exact mul_ne_zero (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.property) hlx
    (by rwa [hφ0, map_zero, eq_comm] at hmap)

universe u v w

variable (R : Type u) [CommSemiring R] (M : Type v) [AddCommMonoid M] [Module R M]
  (N : Type w) [AddCommMonoid N] [Module R N]
  [Module.IsReflexive R (Dual R M)] [Module.IsReflexive R N]

/-- Precomposition with evaluation identifies maps from the double dual to a reflexive
module with maps from the original module, when its dual is reflexive. -/
noncomputable def evalHomEquiv :
    (Dual R (Dual R M) →ₗ[R] N) ≃ₗ[R] (M →ₗ[R] N) where
  toFun g := g.comp (eval R M)
  invFun f := (Module.evalEquiv R N).symm.toLinearMap.comp f.dualMap.dualMap
  left_inv g := by
    ext x
    apply (Module.bijective_dual_eval R N).injective
    ext φ
    obtain ⟨ψ, hψ⟩ := (Module.bijective_dual_eval R (Dual R M)).surjective (φ.comp g)
    have h : φ.comp (g.comp (eval R M)) = ψ := by
      ext m
      exact (LinearMap.congr_fun hψ (eval R M m)).symm
    simpa [LinearMap.dualMap_apply', h] using LinearMap.congr_fun hψ x
  right_inv f := by
    ext m
    apply (Module.bijective_dual_eval R N).injective
    ext φ
    simp
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- The forward map is restriction along evaluation. -/
@[simp]
theorem evalHomEquiv_apply (g : Dual R (Dual R M) →ₗ[R] N) :
    evalHomEquiv R M N g = g.comp (eval R M) := (rfl)

/-- The extension to the double dual is obtained by double dualizing and identifying the
reflexive target with its double dual. -/
theorem evalHomEquiv_symm_apply (f : M →ₗ[R] N) :
    (evalHomEquiv R M N).symm f =
      (Module.evalEquiv R N).symm.toLinearMap.comp f.dualMap.dualMap := (rfl)

/-- The extension restricts to the original map along evaluation. -/
@[simp]
theorem evalHomEquiv_symm_comp_eval (f : M →ₗ[R] N) :
    ((evalHomEquiv R M N).symm f).comp (eval R M) = f :=
  (evalHomEquiv R M N).apply_symm_apply f

/-- The extension agrees pointwise with the original map on evaluation vectors. -/
@[simp]
theorem evalHomEquiv_symm_apply_eval (f : M →ₗ[R] N) (m : M) :
    (evalHomEquiv R M N).symm f (eval R M m) = f m :=
  LinearMap.congr_fun (evalHomEquiv_symm_comp_eval R M N f) m

/-- A map from a module to a reflexive module extends uniquely across evaluation when the
dual of the source is reflexive. -/
theorem existsUnique_comp_eval_eq (f : M →ₗ[R] N) :
    ∃! g : Dual R (Dual R M) →ₗ[R] N, g.comp (eval R M) = f :=
  (evalHomEquiv R M N).toEquiv.bijective.existsUnique f

end TauCeti.Module.Dual

namespace TauCeti

/-- A finite algebra `S` with injective structure map over a domain `A` has an `A`-linear
functional `S → A` that does not vanish at `1`. -/
theorem exists_linearMap_map_one_ne_zero_of_injective {A S : Type*} [CommRing A] [IsDomain A]
    [CommRing S] [Algebra A S] [Module.Finite A S] (hinj : Function.Injective (algebraMap A S)) :
    ∃ l : S →ₗ[A] A, l 1 ≠ 0 := by
  -- Pass to a domain quotient `S ⧸ q` into which `A` embeds, which is torsion-free over `A`.
  obtain ⟨q, hq, hinj'⟩ := Ideal.exists_isPrime_algebraMap_quotient_injective hinj
  have : Module.IsTorsionFree A (S ⧸ q) := Module.isTorsionFree_iff_algebraMap_injective.2 hinj'
  have : Nontrivial (S ⧸ q) := Ideal.Quotient.nontrivial_iff.2 hq.ne_top
  obtain ⟨l, hl⟩ := Module.Dual.injective_eval_iff.1
    (Module.Dual.injective_eval_of_finite (R := A) (M := S ⧸ q)) 1 one_ne_zero
  exact ⟨l ∘ₗ (Ideal.Quotient.mkₐ A q).toLinearMap, by simpa using hl⟩

end TauCeti

namespace Submodule

/-- For a submodule `L` of a module `P` over a domain with `P ⧸ L` finite, if every functional
vanishing on `L` is zero, then `P ⧸ L` is torsion. -/
theorem isTorsion_quotient_of_forall_dual_eq_zero {R P : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup P] [Module R P] {L : Submodule R P} [Module.Finite R (P ⧸ L)]
    (h : ∀ φ : Module.Dual R P, (∀ x ∈ L, φ x = 0) → φ = 0) : Module.IsTorsion R (P ⧸ L) := by
  intro q
  by_contra hq
  let T := torsion R (P ⧸ L)
  have hqT : T.mkQ q ≠ 0 := by
    rwa [Ne, mkQ_apply, Quotient.mk_eq_zero, mem_torsion_iff]
  obtain ⟨ψ, hψ⟩ := TauCeti.Module.Dual.injective_eval_iff.1
    (TauCeti.Module.Dual.injective_eval_of_finite (R := R)) _ hqT
  have h0 := h (ψ ∘ₗ T.mkQ ∘ₗ L.mkQ) fun x hx => by simp [(Quotient.mk_eq_zero L).2 hx]
  obtain ⟨c, rfl⟩ := L.mkQ_surjective q
  exact hψ (by simpa using congr($h0 c))

end Submodule

namespace RingHom

/-- Given a ring homomorphism `f : S →+* k` into an integral domain `k` compatible with
`[Algebra S k]` (`hf : algebraMap S k = f`), and a nonzero `S`-linear functional
`M →ₗ[S] FractionRing k` on a finite `S`-module `M`, there exists a nonzero `f`-semilinear
functional `M →ₛₗ[f] k`. -/
theorem exists_semilinearMap_ne_zero_of_fractionRing {S k : Type*} [CommRing S] [CommRing k]
    [IsDomain k] (f : S →+* k) [Algebra S k] (hf : algebraMap S k = f)
    {M : Type*} [AddCommGroup M] [Module S M] [Module.Finite S M]
    (l : M →ₗ[S] FractionRing k) (hl : l ≠ 0) :
    ∃ l₀ : M →ₛₗ[f] k, l₀ ≠ 0 := by
  have hs1 (s : S) : s • (1 : k) = f s := by
    rw [Algebra.smul_def, mul_one, hf]
  let L : TensorProduct S k M →ₗ[k] FractionRing k := l.liftBaseChange k
  let R : Submodule k (FractionRing k) := LinearMap.range L
  have : Module.Finite k R := Module.Finite.range L
  obtain ⟨m, hm⟩ : ∃ m, l m ≠ 0 := by simpa [LinearMap.ext_iff] using hl
  have hm_mem : l m ∈ R := ⟨1 ⊗ₜ[S] m, by simp [L]⟩
  have hm_ne : (⟨l m, hm_mem⟩ : R) ≠ 0 := by simpa [Subtype.ext_iff] using hm
  obtain ⟨φ, hφ⟩ :=
    (TauCeti.Module.Dual.injective_eval_iff.mp
      (TauCeti.Module.Dual.injective_eval_of_finite (R := k) (M := R)))
      ⟨l m, hm_mem⟩ hm_ne
  let ψ : M →ₛₗ[f] k :=
    { toFun x := φ (L.rangeRestrict (1 ⊗ₜ[S] x))
      map_add' x y := by simp [TensorProduct.tmul_add]
      map_smul' s x := by
        rw [← TensorProduct.smul_tmul, hs1, ← map_smul, ← map_smul]
        simp [TensorProduct.smul_tmul'] }
  refine ⟨ψ, fun h ↦ hφ ?_⟩
  have hL : L.rangeRestrict (1 ⊗ₜ[S] m) = ⟨l m, hm_mem⟩ :=
    Subtype.ext (LinearMap.liftBaseChange_one_tmul k l m)
  simpa [ψ, hL] using DFunLike.congr_fun h m

end RingHom
