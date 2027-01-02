/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.LinearAlgebra.Contraction

/-!
# The trace of an endomorphism of a finite projective module

For a finite projective module `M` over a commutative semiring `R`, the map
`dualTensorHom : Dual R M ⊗[R] M → End R M` is an isomorphism, and the trace of an endomorphism
is its image under the contraction `Dual R M ⊗[R] M → R`, `φ ⊗ m ↦ φ m`. This is the trace of a
finite locally free module (Stacks, Tag 02DU and Tag 0BVH; Kedlaya–Liu, *Relative p-adic Hodge
theory: foundations*, §1.1).

For a related formalization of the same contraction definition, see Mathlib PR
https://github.com/leanprover-community/mathlib4/pull/44636.

Mathlib's `LinearMap.trace R M` is defined through a finite basis and is `0` when `M` has none,
so it is the trace of a finite projective module only when the module is free:
for the idempotent `e = (1, 0)` of `ℚ × ℚ`, the ideal `M = (e)` is projective but not free, and
the identity of `M` has projective trace `e` and Mathlib trace `0`
(`LinearMap.projectiveTrace_nonfree`).

## Main definitions

* `LinearMap.projectiveTrace R M`: the trace `End R M →ₗ[R] R` of a finite projective module,
  `contractLeft R M ∘ₗ (dualTensorHomEquiv R M M).symm`.

## Main statements

* `LinearMap.projectiveTrace_smulRight`: the trace of `x ↦ φ x • m` is `φ m`.
* `LinearMap.projectiveTrace_comp_dualTensorHom_comm_lTensor`: the trace as a closed loop of a
  tensor `t : P ⊗ N` and a pairing `e : N ⊗ M → R`, around a map `f : P → M`.
* `LinearMap.projectiveTrace_cyclic`: `tr_M (g ∘ f) = tr_N (f ∘ g)` for linear maps
  `f : M → N` and `g : N → M` between finite projective modules.
* `LinearMap.projectiveTrace_restrict_of_le`,
  `LinearMap.projectiveTrace_restrict_eq_of_forall_mem`: the trace of an endomorphism with image in
  a finite projective submodule may be taken on that submodule.
* `LinearMap.projectiveTrace_dualMap`: a transpose has the same trace.
* `LinearMap.projectiveTrace_eq_trace`: on finite free modules the projective trace is Mathlib's
  `LinearMap.trace`.
* `LinearMap.projectiveTrace_baseChange`: the trace commutes with extension of scalars.
* `LinearMap.projectiveTrace_prodMap`: the trace is additive on products.
* `LinearMap.projectiveTrace_pi`: the trace of an endomorphism of a finite product is the sum of the
  traces of its diagonal blocks.
* `LinearMap.projectiveTrace_eq_add_of_exact`: over a commutative ring, the trace is additive along
  short exact sequences of finite projective modules. In
  `LinearMap.projectiveTrace_restrict_eq_add_of_exact` the modules are arbitrary and the traces are
  taken on finite projective submodules.
* `LinearMap.algebraMap_projectiveTrace_id`: over a commutative ring, the trace of the identity is
  the locally constant rank `Module.rankAtStalk M`.
* `LinearMap.isNilpotent_projectiveTrace_of_isNilpotent`: over a commutative ring, nilpotent
  endomorphisms have nilpotent trace.

All statements except those of the last three items hold over commutative semirings: the proofs
reduce to pure tensors `φ ⊗ m`, whose endomorphism `φ.smulRight m` has trace `φ m`
(`LinearMap.induction_on_smulRight`).
-/

public section

open Module TensorProduct

namespace LinearMap

section CommSemiring

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]

/-- The trace of an endomorphism of a finite projective module: the contraction
`Dual R M ⊗[R] M → R`, `φ ⊗ m ↦ φ m`, transported along the isomorphism
`dualTensorHomEquiv R M M : Dual R M ⊗[R] M ≃ End R M`. It agrees with `LinearMap.trace` on
finite free modules (`LinearMap.projectiveTrace_eq_trace`) and, unlike it, is the trace of a
finite locally free module when `M` is not free. -/
noncomputable def projectiveTrace : (M →ₗ[R] M) →ₗ[R] R :=
  contractLeft R M ∘ₗ (dualTensorHomEquiv R M M).symm.toLinearMap

/-- The projective trace is characterised by its values on the image of `dualTensorHom`. -/
theorem projectiveTrace_comp_dualTensorHom :
    projectiveTrace R M ∘ₗ dualTensorHom R M M = contractLeft R M := by
  ext x
  simp [projectiveTrace]

variable {R M}

@[simp]
theorem projectiveTrace_dualTensorHom (x : Dual R M ⊗[R] M) :
    projectiveTrace R M (dualTensorHom R M M x) = contractLeft R M x := by
  rw [← comp_apply, projectiveTrace_comp_dualTensorHom]

/-- The trace of the rank-one endomorphism `x ↦ φ x • m` is `φ m`. -/
@[simp]
theorem projectiveTrace_smulRight (φ : Dual R M) (m : M) :
    projectiveTrace R M (φ.smulRight m) = φ m := by
  rw [← dualTensorHom_tmul_eq_smulRight, projectiveTrace_dualTensorHom, contractLeft_apply]

/-- **Cyclicity of the trace** across two finite projective modules:
`tr_M (g ∘ f) = tr_N (f ∘ g)`. -/
theorem projectiveTrace_cyclic {N : Type*} [AddCommMonoid N] [Module R N] [Module.Finite R N]
    [Module.Projective R N] (f : M →ₗ[R] N) (g : N →ₗ[R] M) :
    projectiveTrace R M (g ∘ₗ f) = projectiveTrace R N (f ∘ₗ g) := by
  induction g using induction_on_smulRight with
  | smulRight ψ m =>
    have h₁ : ψ.smulRight m ∘ₗ f = (ψ ∘ₗ f).smulRight m := by ext; simp
    have h₂ : f ∘ₗ ψ.smulRight m = ψ.smulRight (f m) := by ext; simp
    simp [h₁, h₂]
  | add g₁ g₂ h₁ h₂ => simp [add_comp, comp_add, h₁, h₂]

/-- For finite projective submodules `p ≤ q` and an endomorphism `f` which maps `q` into `p`, the
traces of `f` on `q` and on `p` agree. -/
theorem projectiveTrace_restrict_of_le {N : Type*} [AddCommMonoid N] [Module R N]
    {p q : Submodule R N} (h : p ≤ q) [Module.Finite R p] [Module.Projective R p]
    [Module.Finite R q] [Module.Projective R q] {f : N →ₗ[R] N} (hf : ∀ x ∈ q, f x ∈ p) :
    projectiveTrace R q (f.restrict fun x hx ↦ h (hf x hx)) =
      projectiveTrace R p (f.restrict fun x hx ↦ hf x (h hx)) := by
  -- With the inclusion `ι : p → q` and the map `s : q → p` induced by `f`, the two restrictions
  -- are `ι ∘ s` and `s ∘ ι`.
  have h₁ : f.restrict (fun x hx ↦ h (hf x hx)) = Submodule.inclusion h ∘ₗ f.restrict hf := by
    ext; simp
  have h₂ : f.restrict (fun x hx ↦ hf x (h hx)) = f.restrict hf ∘ₗ Submodule.inclusion h := by
    ext; simp
  rw [h₁, h₂, projectiveTrace_cyclic]

/-- The trace of an endomorphism `f` of a finite projective module with image in a finite projective
submodule `p` is its trace on `p`. -/
theorem projectiveTrace_restrict_eq_of_forall_mem {p : Submodule R M} [Module.Finite R p]
    [Module.Projective R p] {f : M →ₗ[R] M} (hf : ∀ x, f x ∈ p) :
    projectiveTrace R p (f.restrict fun x _ ↦ hf x) = projectiveTrace R M f := by
  have h : f.restrict (fun x _ ↦ hf x) = f.codRestrict p hf ∘ₗ p.subtype := by ext; simp
  rw [h, projectiveTrace_cyclic, subtype_comp_codRestrict]

theorem projectiveTrace_mul_comm (f g : Module.End R M) :
    projectiveTrace R M (f * g) = projectiveTrace R M (g * f) :=
  projectiveTrace_cyclic g f

/-- The trace is invariant under conjugation by a linear equivalence. -/
@[simp]
theorem projectiveTrace_conj {N : Type*} [AddCommMonoid N] [Module R N] [Module.Finite R N]
    [Module.Projective R N] (f : M →ₗ[R] M) (e : M ≃ₗ[R] N) :
    projectiveTrace R N (e.conj f) = projectiveTrace R M f := by
  rw [e.conj_apply, ← projectiveTrace_cyclic, ← comp_assoc, e.symm_comp, id_comp]

/-- An endomorphism of a finite projective module and its transpose have the same trace. -/
@[simp]
theorem projectiveTrace_dualMap (f : M →ₗ[R] M) :
    projectiveTrace R (Dual R M) f.dualMap = projectiveTrace R M f := by
  induction f using induction_on_smulRight with
  | smulRight φ m =>
    have : (φ.smulRight m).dualMap = (Dual.eval R M m).smulRight φ := by ext; simp [mul_comm]
    simp [this]
  | add f g hf hg =>
    have : (f + g).dualMap = f.dualMap + g.dualMap := by ext; simp
    simp [this, hf, hg]

/-- The trace of an endomorphism of `R` is its value at `1`. -/
@[simp]
theorem projectiveTrace_self_apply (f : R →ₗ[R] R) : projectiveTrace R R f = f 1 := by
  have : f = (LinearMap.id : Dual R R).smulRight (f 1) := by ext; simp
  rw [this]
  simp

/-- The trace on the zero module vanishes. -/
@[simp]
theorem projectiveTrace_eq_zero_of_subsingleton [Subsingleton M] (f : M →ₗ[R] M) :
    projectiveTrace R M f = 0 := by
  rw [Subsingleton.elim f 0, map_zero]

/-- The trace is additive on products: `tr (f × g) = tr f + tr g`. -/
@[simp]
theorem projectiveTrace_prodMap {N : Type*} [AddCommMonoid N] [Module R N] [Module.Finite R N]
    [Module.Projective R N] (f : M →ₗ[R] M) (g : N →ₗ[R] N) :
    projectiveTrace R (M × N) (f.prodMap g) = projectiveTrace R M f + projectiveTrace R N g := by
  have : f.prodMap g = inl R M N ∘ₗ (f ∘ₗ fst R M N) + inr R M N ∘ₗ (g ∘ₗ snd R M N) := by
    ext <;> simp
  rw [this, map_add, ← projectiveTrace_cyclic (inl R M N), ← projectiveTrace_cyclic (inr R M N)]
  simp [comp_assoc]

/-- The trace of an endomorphism of a finite product `∏ i, N i` is the sum of the traces of its
diagonal blocks `N i → N i`. -/
theorem projectiveTrace_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ι → Type*}
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)] [∀ i, Module.Finite R (N i)]
    [∀ i, Module.Projective R (N i)] (f : (∀ i, N i) →ₗ[R] ∀ i, N i) :
    projectiveTrace R (∀ i, N i) f =
      ∑ i, projectiveTrace R (N i) (proj i ∘ₗ f ∘ₗ single R N i) := by
  have h : f = ∑ i, (f ∘ₗ single R N i) ∘ₗ proj i := LinearMap.ext fun x ↦ by
    simp [← map_sum, Finset.univ_sum_single]
  conv_lhs => rw [h, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ projectiveTrace_cyclic _ _

/-- **Base change of the trace**: extending scalars along `R → A` carries the trace of `f` to the
trace of `A ⊗ f`. -/
@[simp]
theorem projectiveTrace_baseChange (A : Type*) [CommSemiring A] [Algebra R A]
    (f : M →ₗ[R] M) :
    projectiveTrace A (A ⊗[R] M) (f.baseChange A) = algebraMap R A (projectiveTrace R M f) := by
  induction f using induction_on_smulRight with
  | smulRight φ m =>
    have : (φ.smulRight m).baseChange A = (φ.baseChange A).smulRight (1 ⊗ₜ m) := by
      ext x
      simp [smul_tmul']
    simp [this, Algebra.algebraMap_eq_smul_one]
  | add f g hf hg => simp [baseChange_add, hf, hg]

/-- **The trace as a closed loop**: for a tensor `t = ∑ pᵢ ⊗ yᵢ` in `P ⊗ N` and a pairing
`e : N ⊗ M → R`, let `φᵢ = e (yᵢ ⊗ -)`. The trace of `f : P → M` composed with the map
`x ↦ ∑ φᵢ x • pᵢ` is `∑ e (yᵢ ⊗ f pᵢ)`, that is, `e` applied to the swap of `(f ⊗ id) t`. -/
theorem projectiveTrace_comp_dualTensorHom_comm_lTensor {N P : Type*} [AddCommMonoid N]
    [Module R N] [AddCommMonoid P] [Module R P] (f : P →ₗ[R] M) (t : P ⊗[R] N)
    (e : N ⊗[R] M →ₗ[R] R) :
    projectiveTrace R M (f ∘ₗ dualTensorHom R M P (TensorProduct.comm R P (Dual R M)
      (((TensorProduct.mk R N M).compr₂ e).lTensor P t))) =
      e (TensorProduct.comm R M N (f.rTensor N t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul m y =>
    have : f ∘ₗ dualTensorHom R M P ((TensorProduct.mk R N M).compr₂ e y ⊗ₜ m) =
        dualTensorHom R M M ((TensorProduct.mk R N M).compr₂ e y ⊗ₜ f m) := by
      ext; simp
    simp [this]
  | add c c' hc hc' => simp_all [comp_add]

end CommSemiring

section Free

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [Module.Finite R M] [Module.Free R M]

/-- On a finite free module the projective trace is Mathlib's trace. -/
theorem projectiveTrace_eq_trace :
    projectiveTrace R M = LinearMap.trace R M := by
  classical
  let b := Module.Free.chooseBasis R M
  ext f
  induction f using induction_on_smulRight with
  | smulRight φ m =>
    simp only [projectiveTrace_smulRight, trace_eq_matrix_trace R b, Matrix.trace,
      Matrix.diag_apply, LinearMap.toMatrix_apply, smulRight_apply, map_smul, smul_apply,
      smul_eq_mul]
    conv_lhs => rw [← b.sum_repr m]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  | add f g hf hg => simp [hf, hg]

end Free

section CommRing

variable {R M N Q : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup Q] [Module R Q]

/-- **The trace on submodules is additive along a short exact sequence** `0 → N → M → Q → 0` of
modules, which need not be finite or projective. Let `N'`, `M'`, `Q'` be finite projective
submodules such that the maps of the sequence send `N'` into `M'` and `M'` into `Q'`. Let `fN`, `f`,
`fQ` be endomorphisms which commute with the maps of the sequence, such that `fN` and `f` have image
in `N'` and `M'` and `fQ` preserves `Q'`. Then the trace of `f` on `M'` is the sum of the traces of
`fN` on `N'` and of `fQ` on `Q'`. -/
theorem projectiveTrace_restrict_eq_add_of_exact {i : N →ₗ[R] M} {p : M →ₗ[R] Q}
    (hi : Function.Injective i) (hp : Function.Surjective p) (hex : Function.Exact i p)
    {N' : Submodule R N} {M' : Submodule R M} {Q' : Submodule R Q}
    [Module.Finite R N'] [Module.Projective R N'] [Module.Finite R M'] [Module.Projective R M']
    [Module.Finite R Q'] [Module.Projective R Q'] (hi' : ∀ x ∈ N', i x ∈ M')
    (hp' : ∀ x ∈ M', p x ∈ Q') {f : M →ₗ[R] M} {fN : N →ₗ[R] N} {fQ : Q →ₗ[R] Q}
    (hf : ∀ x, f x ∈ M') (hfN : ∀ x, fN x ∈ N') (hfQ : ∀ x ∈ Q', fQ x ∈ Q')
    (hN : f ∘ₗ i = i ∘ₗ fN) (hQ : p ∘ₗ f = fQ ∘ₗ p) :
    projectiveTrace R M' (f.restrict fun x _ ↦ hf x) =
      projectiveTrace R N' (fN.restrict fun x _ ↦ hfN x) +
        projectiveTrace R Q' (fQ.restrict hfQ) := by
  replace hN (x) : f (i x) = i (fN x) := congr($hN x)
  replace hQ (x) : p (f x) = fQ (p x) := congr($hQ x)
  -- A section `l : Q' → M` of `p`, and `r : M' → N` with `i (r x) = x - l (p x)`.
  obtain ⟨l, hl⟩ := Module.projective_lifting_property p Q'.subtype hp
  replace hl (x) : p (l x) = x := congr($hl x)
  let r := (M'.subtype - l ∘ₗ p.restrict hp').codRestrictOfInjective i hi fun x ↦
    (hex _).1 (by simp [hl])
  have hr (x) : i (r x) = x - l (p.restrict hp' x) :=
    codRestrictOfInjective_comp_apply ..
  have hri (x) : r (i.restrict hi' x) = x := hi <| by
    have : p.restrict hp' (i.restrict hi' x) = 0 := by ext; simp [hex.apply_apply_eq_zero]
    simp [hr, this]
  -- On `M'` the endomorphism `f` is `i fN r + f l p`, and the trace is cyclic.
  have h : f.restrict (fun x _ ↦ hf x) = i.restrict hi' ∘ₗ (fN.codRestrict N' hfN ∘ₗ r) +
      (f.codRestrict M' hf ∘ₗ l) ∘ₗ p.restrict hp' := by
    ext x
    simp [← hN, hr]
  rw [h, map_add, projectiveTrace_cyclic, projectiveTrace_cyclic (p.restrict hp')]
  congr 2 <;> ext x
  · simp [hri]
  · simp [hQ, hl]

variable [Module.Finite R M] [Module.Projective R M] [Module.Finite R N] [Module.Projective R N]
  [Module.Finite R Q] [Module.Projective R Q]

/-- **The trace is additive along a short exact sequence** `0 → N → M → Q → 0` of finite projective
modules: if the endomorphisms `fN`, `f`, `fQ` commute with the maps of the sequence, then
`tr f = tr fN + tr fQ`. For free `N` and `Q` and Mathlib's trace this is
`LinearMap.trace_eq_add_of_exact`. -/
theorem projectiveTrace_eq_add_of_exact {i : N →ₗ[R] M} {p : M →ₗ[R] Q}
    (hi : Function.Injective i) (hp : Function.Surjective p) (hex : Function.Exact i p)
    {f : M →ₗ[R] M} {fN : N →ₗ[R] N} {fQ : Q →ₗ[R] Q} (hN : f ∘ₗ i = i ∘ₗ fN)
    (hQ : p ∘ₗ f = fQ ∘ₗ p) :
    projectiveTrace R M f = projectiveTrace R N fN + projectiveTrace R Q fQ := by
  have := Module.Projective.of_equiv (Submodule.topEquiv (R := R) (M := M)).symm
  have := Module.Projective.of_equiv (Submodule.topEquiv (R := R) (M := N)).symm
  have := Module.Projective.of_equiv (Submodule.topEquiv (R := R) (M := Q)).symm
  rw [← projectiveTrace_restrict_eq_of_forall_mem (p := ⊤) (f := f) fun _ ↦ Submodule.mem_top,
    ← projectiveTrace_restrict_eq_of_forall_mem (p := ⊤) (f := fN) fun _ ↦ Submodule.mem_top,
    ← projectiveTrace_restrict_eq_of_forall_mem (p := ⊤) (f := fQ) fun _ ↦ Submodule.mem_top]
  exact projectiveTrace_restrict_eq_add_of_exact hi hp hex (fun _ _ ↦ Submodule.mem_top)
    (fun _ _ ↦ Submodule.mem_top) _ _ _ hN hQ

end CommRing

section CommRingAddCommMonoid

variable {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]

/-- The trace of a nilpotent endomorphism of a finite projective module is nilpotent. -/
theorem isNilpotent_projectiveTrace_of_isNilpotent {f : M →ₗ[R] M} (hf : IsNilpotent f) :
    IsNilpotent (projectiveTrace R M f) := by
  -- `M` is a direct summand of a finite free module `F`; transport `f` to `F`.
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  have hps (y : M) : p (s y) = y := congr($hs y)
  have key (j : ℕ) (x : Fin n → R) :
      ((s ∘ₗ f ∘ₗ p) ^ (j + 1)) x = s ((f ^ (j + 1)) (p x)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ' (s ∘ₗ f ∘ₗ p), mul_apply_eq_comp, ih, pow_succ' f (j + 1),
        mul_apply_eq_comp]
      simp only [comp_apply, hps]
  obtain ⟨k, hk⟩ := hf
  have hf' : IsNilpotent (s ∘ₗ f ∘ₗ p) :=
    ⟨k + 1, LinearMap.ext fun x ↦ by rw [key, pow_succ, hk, zero_mul]; simp⟩
  rw [← comp_id f, ← hs, ← comp_assoc, projectiveTrace_cyclic, projectiveTrace_eq_trace]
  exact isNilpotent_trace_of_isNilpotent hf'

end CommRingAddCommMonoid

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]

/-- The trace of the identity is the locally constant rank: its image in the localisation at a
prime `p` is the rank of `M` at `p`. -/
theorem algebraMap_projectiveTrace_id (p : PrimeSpectrum R) :
    algebraMap R (Localization.AtPrime p.asIdeal) (projectiveTrace R M LinearMap.id) =
      rankAtStalk M p := by
  have : Module.Free (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal ⊗[R] M) :=
    free_of_flat_of_isLocalRing
  rw [← projectiveTrace_baseChange, baseChange_id, projectiveTrace_eq_trace, trace_id,
    rankAtStalk_eq_finrank_tensorProduct]

end CommRing

end LinearMap
