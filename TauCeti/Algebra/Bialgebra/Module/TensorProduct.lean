/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.Algebra.TensorProduct.Module
import TauCeti.Algebra.Group.Action.List
import TauCeti.Algebra.Group.Action.Pow

/-!
# Coproduct actions on tensor products of modules

For a bialgebra `H` over a commutative semiring `R`, its coproduct acts on the tensor product
of two `H`-modules. `BialgebraModule.Tensor` is a type synonym of the native `R`-tensor
product, with this coproduct action. A synonym is necessary because the native tensor
product's left-factor scalar action would otherwise compete with the coproduct action.
The original factor `R`-module structures are retained; `tensorEquiv` identifies the base action
with the native tensor action.

`tensorEquiv` identifies the underlying `R`-module with the native tensor product; `tmul`
constructs pure tensors. `tensorBasis` transports a pair of bases to a pure-tensor basis of the
coproduct module, with coordinate formulas for pure tensors. `tensorMap` tensors native
`H`-linear intertwiners. If these are the actions of `a` and `b` on the two factors, their tensor
product is the action of `a ⊗ b` (`tensorEquiv_tensorMap_eq_tensorPairAction`).
If `n` is in the `R`-span of a set `t`, then `m ⊗ n` is in the `H`-span of the tensors `m ⊗ n'` with
`n' ∈ t` (`tmul_mem_span_image_left`), and likewise in the first factor
(`tmul_mem_span_image_right`).

The coproduct action restricts `tensorPairAction` along `Bialgebra.comulAlgHom`.

`BialgebraModule.Trivial` is the base semiring with `H` acting through its counit, and
`counitMap` is the counit as an `H`-linear map from the regular module onto it. The
associativity equivalence `assoc` (with its naturality `tensorMap_tensorMap_assoc` and pentagon
coherence `assoc_pentagon`) and the unit equivalences `lid` and `rid` are the native
tensor-product equivalences, which are `H`-linear by coassociativity and the two counit laws.
Together with the trivial module these are the data of the monoidal structure on modules over a
bialgebra; see C. Kassel, *Quantum Groups*, Chapter III.

The effect of `assoc` on sets of pure tensors is `assoc_image_image2_tmul`.
On the native threefold tensor products, `assoc` and its inverse are the native associativity
equivalences (`congr_tensorEquiv_assoc`, `congr_tensorEquiv_assoc_symm`), and whiskering an
intertwiner is `LinearMap.lTensor` or `LinearMap.rTensor` of its native form
(`congr_tensorEquiv_tensorMap_lTensor`, `congr_tensorEquiv_tensorMap_rTensor`).
-/

public section

open scoped TensorProduct

namespace TauCeti.BialgebraModule

/-- The tensor product over `R`, with a separate carrier for the coproduct action of `H`.

The synonym separates that action from the native tensor product's left-factor action.
The module structures reuse the native tensor structures locally;
the action itself is characterized by `tensorEquiv_smul`.
Its base action agrees with the native tensor action under `tensorEquiv`. -/
def Tensor (R _H M N : Type*) [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] := M ⊗[R] N

instance (R H M N : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] : AddCommMonoid (Tensor R H M N) :=
  inferInstanceAs (AddCommMonoid (M ⊗[R] N))

instance (R H M N : Type*) [CommSemiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] : AddCommGroup (Tensor R H M N) :=
  inferInstanceAs (AddCommGroup (M ⊗[R] N))

section Action

variable (R H : Type*) [CommSemiring R] [Semiring H] [Bialgebra R H]

section AddCommMonoid

variable (M N : Type*)
  [AddCommMonoid M] [Module R M] [Module H M] [IsScalarTower R H M]
  [AddCommMonoid N] [Module R N] [Module H N] [IsScalarTower R H N]

/-- The representation of `H` on the native tensor product obtained from its coproduct. -/
noncomputable def tensorAction : H →ₐ[R] Module.End R (M ⊗[R] N) :=
  (tensorPairAction R M N).comp (Bialgebra.comulAlgHom R H)

/-- The coproduct action is the pair action applied to the coproduct. -/
theorem tensorAction_apply (h : H) (x : M ⊗[R] N) :
    tensorAction R H M N h x =
      tensorPairAction R M N (Coalgebra.comul h) x := by rfl

/-- The coproduct module structure on the tensor carrier. -/
@[no_expose] noncomputable instance : Module H (Tensor R H M N) :=
  Module.compHom (M ⊗[R] N) (tensorAction R H M N).toRingHom

/-- The base action is restriction of the coproduct action along the algebra map.

For the canonical algebra structure when `H = R`, this presentation also aligns the two
scalar actions.
The underlying equivalence below identifies it with the original native tensor action.
The priority keeps this presentation ahead of generic natural and integer scalar actions. -/
noncomputable instance (priority := 1100) : Module R (Tensor R H M N) :=
  Module.compHom (Tensor R H M N) (algebraMap R H)

/-- The coproduct module is compatible with the caller's base scalar action. -/
instance : IsScalarTower R H (Tensor R H M N) := IsScalarTower.of_compHom R H (Tensor R H M N)

/-- The underlying `R`-linear identification with the native tensor product. -/
noncomputable def tensorEquiv : Tensor R H M N ≃ₗ[R] M ⊗[R] N :=
  let e : Tensor R H M N ≃+ M ⊗[R] N := AddEquiv.refl _
  e.toLinearEquiv fun r x => LinearMap.congr_fun ((tensorAction R H M N).commutes r) x

/-- Finite base modules have a finite tensor product with the coproduct action. -/
instance [Module.Finite R M] [Module.Finite R N] : Module.Finite R (Tensor R H M N) :=
  Module.Finite.of_surjective (tensorEquiv R H M N).symm.toLinearMap
    (tensorEquiv R H M N).symm.surjective

/-- The underlying equivalence expresses the action through the coproduct representation. -/
@[simp]
theorem tensorEquiv_smul (h : H) (x : Tensor R H M N) :
    tensorEquiv R H M N (h • x) =
      tensorAction R H M N h (tensorEquiv R H M N x) := by rfl

variable {M N}

/-- A pure tensor in the carrier with the coproduct action. -/
noncomputable def tmul (m : M) (n : N) : Tensor R H M N :=
  (tensorEquiv R H M N).symm (m ⊗ₜ[R] n)

/-- The underlying equivalence sends a pure tensor to the native pure tensor. -/
@[simp] theorem tensorEquiv_tmul (m : M) (n : N) :
    tensorEquiv R H M N (tmul R H m n) = m ⊗ₜ[R] n := by
  simp [tmul]

/-- The inverse underlying equivalence constructs pure tensors. -/
@[simp] theorem tensorEquiv_symm_tmul (m : M) (n : N) :
    (tensorEquiv R H M N).symm (m ⊗ₜ[R] n) = tmul R H m n := by rfl

/-- The pure-tensor basis of two modules, transported to the carrier with the coproduct action. -/
noncomputable def tensorBasis {ι κ : Type*} (b : Module.Basis ι R M) (c : Module.Basis κ R N) :
    Module.Basis (ι × κ) R (Tensor R H M N) :=
  (b.tensorProduct c).map (tensorEquiv R H M N).symm

/-- The coproduct tensor basis consists of pure tensors of the two original basis vectors. -/
@[simp]
theorem tensorBasis_apply {ι κ : Type*} (b : Module.Basis ι R M) (c : Module.Basis κ R N)
    (p : ι × κ) :
    tensorBasis R H b c p = tmul R H (b p.1) (c p.2) := by
  rcases p with ⟨i, j⟩
  simp [tensorBasis, Module.Basis.tensorProduct_apply]

/-- The coordinates of a pure tensor are the products of its two factor coordinates. -/
@[simp]
theorem tensorBasis_repr_tmul {ι κ : Type*} (b : Module.Basis ι R M) (c : Module.Basis κ R N)
    (x : M) (y : N) (p : ι × κ) :
    (tensorBasis R H b c).repr (tmul R H x y) p = b.repr x p.1 * c.repr y p.2 := by
  rw [tensorBasis, Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
    tensorEquiv_tmul, Module.Basis.tensorProduct_repr_tmul_apply]
  simp only [smul_eq_mul, mul_comm]

/-- Pure tensors are additive in the first factor. -/
@[simp] theorem add_tmul (m m' : M) (n : N) :
    tmul R H (m + m') n = tmul R H m n + tmul R H m' n :=
  (tensorEquiv R H M N).injective (by simp [TensorProduct.add_tmul])

/-- Pure tensors are additive in the second factor. -/
@[simp] theorem tmul_add (m : M) (n n' : N) :
    tmul R H m (n + n') = tmul R H m n + tmul R H m n' :=
  (tensorEquiv R H M N).injective (by simp [TensorProduct.tmul_add])

/-- A zero first factor gives the zero tensor. -/
@[simp] theorem zero_tmul (n : N) : tmul R H (0 : M) n = 0 :=
  (tensorEquiv R H M N).injective (by simp)

/-- A zero second factor gives the zero tensor. -/
@[simp] theorem tmul_zero (m : M) : tmul R H m (0 : N) = 0 :=
  (tensorEquiv R H M N).injective (by simp)

/-- Pure tensors distribute over finite sums in the first factor. -/
theorem sum_tmul {ι : Type*} (s : Finset ι) (m : ι → M) (n : N) :
    tmul R H (∑ i ∈ s, m i) n = ∑ i ∈ s, tmul R H (m i) n :=
  (tensorEquiv R H M N).injective (by simp [TensorProduct.sum_tmul])

/-- Pure tensors distribute over finite sums in the second factor. -/
theorem tmul_sum {ι : Type*} (s : Finset ι) (m : M) (n : ι → N) :
    tmul R H m (∑ i ∈ s, n i) = ∑ i ∈ s, tmul R H m (n i) :=
  (tensorEquiv R H M N).injective (by simp [TensorProduct.tmul_sum])

/-- Base scalars may be applied to the first factor. -/
theorem smul_tmul' (r : R) (m : M) (n : N) :
    r • tmul R H m n = tmul R H (r • m) n :=
  (tensorEquiv R H M N).injective (by simp [TensorProduct.smul_tmul'])

/-- Base scalars may be applied to the second factor. -/
@[simp] theorem tmul_smul (r : R) (m : M) (n : N) :
    tmul R H m (r • n) = r • tmul R H m n :=
  (tensorEquiv R H M N).injective (by simp)

variable {R H} in
/-- If `n` is in the `R`-span of `t`, then `m ⊗ n` is an `H`-combination of the tensors
`m ⊗ n'` with `n' ∈ t`. -/
theorem tmul_mem_span_image_left (m : M) {t : Set N} {n : N} (hn : n ∈ Submodule.span R t) :
    tmul R H m n ∈ Submodule.span H (tmul R H m '' t) := by
  have := Submodule.apply_mem_span_image_of_mem_span
    ((tensorEquiv R H M N).symm.toLinearMap ∘ₗ TensorProduct.mk R M N m) hn
  simpa [Function.comp_def] using Submodule.span_le_restrictScalars R H _ this

variable {R H} in
/-- If `m` is in the `R`-span of `s`, then `m ⊗ n` is an `H`-combination of the tensors
`m' ⊗ n` with `m' ∈ s`. -/
theorem tmul_mem_span_image_right (n : N) {s : Set M} {m : M} (hm : m ∈ Submodule.span R s) :
    tmul R H m n ∈ Submodule.span H ((tmul R H · n) '' s) := by
  have := Submodule.apply_mem_span_image_of_mem_span
    ((tensorEquiv R H M N).symm.toLinearMap ∘ₗ (TensorProduct.mk R M N).flip n) hm
  simpa [Function.comp_def] using Submodule.span_le_restrictScalars R H _ this

section Induction

variable {R H}

/-- Prove a proposition about coproduct tensors by pure tensors and addition. -/
@[elab_as_elim] theorem Tensor.inductionOn {P : Tensor R H M N → Prop}
    (x : Tensor R H M N) (htmul : ∀ m n, P (tmul R H m n))
    (hadd : ∀ x y, P x → P y → P (x + y)) : P x := by
  have h : ∀ y : M ⊗[R] N, P ((tensorEquiv R H M N).symm y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul m n => exact htmul m n
    | add y z hy hz => simpa only [map_add] using hadd _ _ hy hz
  simpa using h (tensorEquiv R H M N x)

/-- Two `H`-linear maps from the coproduct tensor carrier agree if they agree on pure tensors. -/
@[ext] theorem Tensor.ext {P : Type*} [AddCommMonoid P] [Module H P]
    {f g : Tensor R H M N →ₗ[H] P}
    (h : ∀ m n, f (tmul R H m n) = g (tmul R H m n)) : f = g := by
  apply LinearMap.ext
  intro x
  exact Tensor.inductionOn x h fun x y hx hy ↦ by simp only [map_add, hx, hy]

/-- The coproduct action on a pure tensor, in any finite representation `∑ᵢ h₁ᵢ ⊗ h₂ᵢ` of the
coproduct of `h`: `h • (m ⊗ n) = ∑ᵢ h₁ᵢ • m ⊗ h₂ᵢ • n`. -/
theorem smul_tmul_eq_sum {h : H} {ι : Type*} (𝓡 : Coalgebra.Repr R h ι) (m : M) (n : N) :
    h • tmul R H m n = ∑ i ∈ 𝓡.index, tmul R H (𝓡.left i • m) (𝓡.right i • n) := by
  apply (tensorEquiv R H M N).injective
  simp [tensorEquiv_smul, tensorAction_apply, ← 𝓡.eq, map_sum]

/-- The coproduct action on a pure tensor, for a coproduct written as a linear combination of pure
tensors: if `Δ(h) = ∑ᵢ cᵢ (fᵢ ⊗ gᵢ)`, then `h • (m ⊗ n) = ∑ᵢ cᵢ (fᵢ • m ⊗ gᵢ • n)`. -/
theorem smul_tmul_of_comul_eq_sum {h : H} {ι : Type*} {s : Finset ι} {c : ι → R} {f g : ι → H}
    (hh : Coalgebra.comul (R := R) h = ∑ i ∈ s, c i • (f i ⊗ₜ[R] g i)) (m : M) (n : N) :
    h • tmul R H m n = ∑ i ∈ s, c i • tmul R H (f i • m) (g i • n) := by
  refine (smul_tmul_eq_sum (h := h)
    { index := s, left := fun i ↦ c i • f i, right := g, eq := ?_ } m n).trans ?_
  · simp only [hh, TensorProduct.smul_tmul']
  · simp only [smul_assoc, smul_tmul']

/-- An element with coproduct `a ⊗ a` acts on the coproduct tensor product as the tensor product
of its actions on the two factors. -/
theorem tensorEquiv_smul_of_comul_eq_tmul {a : H} (ha : Coalgebra.comul (R := R) a = a ⊗ₜ[R] a)
    (x : Tensor R H M N) :
    tensorEquiv R H M N (a • x) =
      TensorProduct.map (Algebra.lsmul R R M a) (Algebra.lsmul R R N a)
        (tensorEquiv R H M N x) := by
  rw [tensorEquiv_smul, tensorAction_apply, ha]
  induction tensorEquiv R H M N x using TensorProduct.inductionOn with
  | tmul m n => simp
  | add y z hy hz => simp only [map_add, hy, hz]

/-- If `h` acts locally nilpotently on the pure tensors, then it acts locally nilpotently on the
coproduct tensor product. -/
theorem exists_pow_smul_eq_zero_of_tmul {h : H}
    (hmn : ∀ (m : M) (n : N), ∃ r : ℕ, h ^ r • tmul R H m n = 0) (x : Tensor R H M N) :
    ∃ r : ℕ, h ^ r • x = 0 := by
  induction x using Tensor.inductionOn with
  | htmul m n => exact hmn m n
  | hadd x y hx hy =>
    obtain ⟨r, hr⟩ := hx
    obtain ⟨s, hs⟩ := hy
    exact ⟨r + s, by rw [smul_add, pow_smul_eq_zero_of_le (by omega) hr,
      pow_smul_eq_zero_of_le (by omega) hs, add_zero]⟩

/-- Suppose that `Δ(g i) = g i ⊗ b i + a i ⊗ g i` for `i ∈ S`, and that for `i, j ∈ S` the element
`g i` commutes with `a j` and with `b j` up to a scalar. If all words of length `r` in the `g i`,
`i ∈ S`, kill `m`, and all those of length `s` kill `n`, then all those of length at least
`r + s - 1` kill `m ⊗ n`. -/
theorem list_prod_map_smul_tmul_eq_zero {ι : Type*} {g a b : ι → H} {S : Set ι}
    (hg : ∀ i ∈ S, Coalgebra.comul (R := R) (g i) = g i ⊗ₜ[R] b i + a i ⊗ₜ[R] g i)
    (ha : ∀ i ∈ S, ∀ j ∈ S, ∃ c : R, g i * a j = c • (a j * g i))
    (hb : ∀ i ∈ S, ∀ j ∈ S, ∃ c : R, g i * b j = c • (b j * g i)) {r s : ℕ} {m : M} {n : N}
    (hm : ∀ w : List ι, (∀ i ∈ w, i ∈ S) → w.length = r → (w.map g).prod • m = 0)
    (hn : ∀ w : List ι, (∀ i ∈ w, i ∈ S) → w.length = s → (w.map g).prod • n = 0)
    (w : List ι) (hS : ∀ i ∈ w, i ∈ S) (hw : r + s ≤ w.length + 1) :
    (w.map g).prod • tmul R H m n = 0 := by
  have hm0 (h : r = 0) : m = 0 := by simpa using hm [] (by simp) h.symm
  have hn0 (h : s = 0) : n = 0 := by simpa using hn [] (by simp) h.symm
  induction w using List.reverseRecOn generalizing r s m n with
  | nil =>
    obtain h | h : r = 0 ∨ s = 0 := by simp at hw; omega
    · simp [hm0 h]
    · simp [hn0 h]
  | append_singleton w i ih =>
    have hi : i ∈ S := hS i (by simp)
    have hSw : ∀ j ∈ w, j ∈ S := fun j hj ↦ hS j (by simp [hj])
    have hi' : g i • tmul R H m n = tmul R H (g i • m) (b i • n) + tmul R H (a i • m) (g i • n) :=
      (tensorEquiv R H M N).injective (by simp [tensorAction_apply, hg i hi])
    simp only [List.length_append, List.length_singleton] at hw
    have h1 : (w.map g).prod • tmul R H (g i • m) (b i • n) = 0 := by
      rcases r with _ | r
      · simp [hm0 rfl]
      · have hm' := list_prod_map_smul_smul_eq_zero hi hm
        have hn' (v : List ι) (hv : ∀ j ∈ v, j ∈ S) (hvs : v.length = s) :=
          list_prod_map_smul_smul_eq_zero_of_mul_eq_smul R (fun j hj ↦ hb j (hv j hj) i hi)
            (hn v hv hvs)
        exact ih hm' hn' hSw (by omega) (fun h ↦ by simpa using hm' [] (by simp) h.symm)
          fun h ↦ by simp [hn0 h]
    have h2 : (w.map g).prod • tmul R H (a i • m) (g i • n) = 0 := by
      rcases s with _ | s
      · simp [hn0 rfl]
      · have hn' := list_prod_map_smul_smul_eq_zero hi hn
        have hm' (v : List ι) (hv : ∀ j ∈ v, j ∈ S) (hvr : v.length = r) :=
          list_prod_map_smul_smul_eq_zero_of_mul_eq_smul R (fun j hj ↦ ha j (hv j hj) i hi)
            (hm v hv hvr)
        exact ih hm' hn' hSw (by omega) (fun h ↦ by simp [hm0 h])
          fun h ↦ by simpa using hn' [] (by simp) h.symm
    simp [mul_smul, hi', smul_add, h1, h2]

end Induction

section TensorMap

variable {M' N' M'' N'' : Type*}
  [AddCommMonoid M'] [Module R M'] [Module H M'] [IsScalarTower R H M']
  [AddCommMonoid N'] [Module R N'] [Module H N'] [IsScalarTower R H N']
  [AddCommMonoid M''] [Module R M''] [Module H M''] [IsScalarTower R H M'']
  [AddCommMonoid N''] [Module R N''] [Module H N''] [IsScalarTower R H N'']

/-- The tensor product of native `H`-linear intertwiners, for the coproduct actions. -/
noncomputable def tensorMap (f : M →ₗ[H] M') (g : N →ₗ[H] N') :
    Tensor R H M N →ₗ[H] Tensor R H M' N' where
  toAddHom := ((tensorEquiv R H M' N').symm.toLinearMap.comp
    ((TensorProduct.map (f.restrictScalars R) (g.restrictScalars R)).comp
      (tensorEquiv R H M N).toLinearMap)).toAddHom
  map_smul' h x := by
    apply (tensorEquiv R H M' N').injective
    simpa [tensorAction_apply] using
      tensorPairAction_natural R f g (Coalgebra.comul h) (tensorEquiv R H M N x)

/-- The underlying map of a tensor intertwiner is the native tensor product of maps. -/
@[simp] theorem tensorEquiv_tensorMap (f : M →ₗ[H] M') (g : N →ₗ[H] N')
    (x : Tensor R H M N) :
    tensorEquiv R H M' N' (tensorMap R H f g x) =
      TensorProduct.map (f.restrictScalars R) (g.restrictScalars R)
        (tensorEquiv R H M N x) := by rfl

/-- If the `H`-linear endomorphisms `f` and `g` are the actions of elements `a` and `b` of `H` on
modules `M` and `N`, then `f ⊗ g` is the action of `a ⊗ b` on `M ⊗ N`. -/
theorem tensorEquiv_tensorMap_eq_tensorPairAction {a b : H} {f : M →ₗ[H] M} {g : N →ₗ[H] N}
    (hf : ∀ m, f m = a • m) (hg : ∀ n, g n = b • n) (x : Tensor R H M N) :
    tensorEquiv R H M N (tensorMap R H f g x) =
      tensorPairAction R M N (a ⊗ₜ[R] b) (tensorEquiv R H M N x) := by
  have hf' : f.restrictScalars R = Algebra.lsmul R R M a :=
    LinearMap.ext fun m => by rw [LinearMap.restrictScalars_apply, hf, Algebra.lsmul_coe]
  have hg' : g.restrictScalars R = Algebra.lsmul R R N b :=
    LinearMap.ext fun n => by rw [LinearMap.restrictScalars_apply, hg, Algebra.lsmul_coe]
  rw [tensorEquiv_tensorMap, hf', hg', tensorPairAction_tmul_eq_map]

/-- A tensor intertwiner acts on pure tensors by its two component maps. -/
@[simp] theorem tensorMap_tmul (f : M →ₗ[H] M') (g : N →ₗ[H] N') (m : M) (n : N) :
    tensorMap R H f g (tmul R H m n) = tmul R H (f m) (g n) :=
  (tensorEquiv R H M' N').injective (by simp)

/-- Tensoring with the zero intertwiner on the left gives zero. -/
@[simp] theorem tensorMap_zero_left (g : N →ₗ[H] N') : tensorMap R H (0 : M →ₗ[H] M') g = 0 :=
  Tensor.ext fun _ _ => by simp

/-- Tensoring with the zero intertwiner on the right gives zero. -/
@[simp] theorem tensorMap_zero_right (f : M →ₗ[H] M') : tensorMap R H f (0 : N →ₗ[H] N') = 0 :=
  Tensor.ext fun _ _ => by simp

/-- `tensorMap` is additive in its left intertwiner argument. -/
@[simp] theorem tensorMap_add_left (f₁ f₂ : M →ₗ[H] M') (g : N →ₗ[H] N') :
    tensorMap R H (f₁ + f₂) g = tensorMap R H f₁ g + tensorMap R H f₂ g :=
  Tensor.ext fun _ _ => by simp [add_tmul]

/-- `tensorMap` is additive in its right intertwiner argument. -/
@[simp] theorem tensorMap_add_right (f : M →ₗ[H] M') (g₁ g₂ : N →ₗ[H] N') :
    tensorMap R H f (g₁ + g₂) = tensorMap R H f g₁ + tensorMap R H f g₂ :=
  Tensor.ext fun _ _ => by simp [tmul_add]

/-- `tensorMap` commutes with finite sums in its left intertwiner argument. -/
theorem tensorMap_sum_left {ι : Type*} (s : Finset ι) (f : ι → (M →ₗ[H] M')) (g : N →ₗ[H] N') :
    tensorMap R H (∑ i ∈ s, f i) g = ∑ i ∈ s, tensorMap R H (f i) g :=
  Tensor.ext fun _ _ => by simp [sum_tmul]

/-- `tensorMap` commutes with finite sums in its right intertwiner argument. -/
theorem tensorMap_sum_right {ι : Type*} (s : Finset ι) (f : M →ₗ[H] M') (g : ι → (N →ₗ[H] N')) :
    tensorMap R H f (∑ i ∈ s, g i) = ∑ i ∈ s, tensorMap R H f (g i) :=
  Tensor.ext fun _ _ => by simp [tmul_sum]

/-- Tensor products of intertwiners preserve composition. -/
theorem tensorMap_comp (f : M →ₗ[H] M') (f' : M' →ₗ[H] M'')
    (g : N →ₗ[H] N') (g' : N' →ₗ[H] N'') :
    tensorMap R H (f'.comp f) (g'.comp g) =
      (tensorMap R H f' g').comp (tensorMap R H f g) :=
  Tensor.ext fun _ _ => by simp

/-- Tensor products of module isomorphisms, for the coproduct actions. -/
noncomputable def tensorCongr (f : M ≃ₗ[H] M') (g : N ≃ₗ[H] N') :
    Tensor R H M N ≃ₗ[H] Tensor R H M' N' :=
  LinearEquiv.ofLinearMap (tensorMap R H f.toLinearMap g.toLinearMap)
    (tensorMap R H f.symm.toLinearMap g.symm.toLinearMap)
    (by ext m n; simp) (by ext m n; simp)

/-- The underlying linear map of a tensor isomorphism is the tensor product of the maps. -/
@[simp] theorem toLinearMap_tensorCongr (f : M ≃ₗ[H] M') (g : N ≃ₗ[H] N') :
    (tensorCongr R H f g).toLinearMap = tensorMap R H f.toLinearMap g.toLinearMap := by rfl

/-- Inverting a tensor isomorphism tensors the inverse isomorphisms. -/
@[simp] theorem tensorCongr_symm (f : M ≃ₗ[H] M') (g : N ≃ₗ[H] N') :
    (tensorCongr R H f g).symm = tensorCongr R H f.symm g.symm := by rfl

/-- Composing tensor maps acts by composing the two component intertwiners. -/
@[simp] theorem tensorMap_tensorMap_apply (f : M →ₗ[H] M') (f' : M' →ₗ[H] M'')
    (g : N →ₗ[H] N') (g' : N' →ₗ[H] N'') (x : Tensor R H M N) :
    tensorMap R H f' g' (tensorMap R H f g x) =
      tensorMap R H (f'.comp f) (g'.comp g) x := by
  exact congrArg (fun t => t x) (tensorMap_comp R H f f' g g').symm

/-- Tensor products of module isomorphisms preserve composition. -/
theorem tensorCongr_trans (f : M ≃ₗ[H] M') (f' : M' ≃ₗ[H] M'')
    (g : N ≃ₗ[H] N') (g' : N' ≃ₗ[H] N'') :
    tensorCongr R H (f.trans f') (g.trans g') =
      (tensorCongr R H f g).trans (tensorCongr R H f' g') := by
  apply LinearEquiv.toLinearMap_injective
  simp only [toLinearMap_tensorCongr, LinearEquiv.coe_trans, tensorMap_comp]

/-- The tensor isomorphism has underlying map the tensor product of the two maps. -/
theorem tensorCongr_apply (f : M ≃ₗ[H] M') (g : N ≃ₗ[H] N') (x : Tensor R H M N) :
    tensorCongr R H f g x = tensorMap R H f.toLinearMap g.toLinearMap x := by rfl

/-- Tensor products of isomorphisms act componentwise on pure tensors. -/
@[simp] theorem tensorCongr_tmul (f : M ≃ₗ[H] M') (g : N ≃ₗ[H] N') (m : M) (n : N) :
    tensorCongr R H f g (tmul R H m n) = tmul R H (f m) (g n) := by
  simp [tensorCongr]

variable (M N)

/-- Tensoring the identity intertwiners gives the identity. -/
@[simp] theorem tensorMap_id :
    tensorMap R H (LinearMap.id : M →ₗ[H] M) (LinearMap.id : N →ₗ[H] N) =
      LinearMap.id :=
  Tensor.ext fun _ _ => by simp

/-- Tensoring identity isomorphisms gives the identity isomorphism. -/
@[simp] theorem tensorCongr_refl :
    tensorCongr R H (LinearEquiv.refl H M) (LinearEquiv.refl H N) =
      LinearEquiv.refl H (Tensor R H M N) := by
  apply LinearEquiv.toLinearMap_injective
  simp

end TensorMap

end AddCommMonoid

section AddCommGroup

variable {M N : Type*}
  [AddCommGroup M] [Module R M] [Module H M] [IsScalarTower R H M]
  [AddCommGroup N] [Module R N] [Module H N] [IsScalarTower R H N]

/-- Negating the first factor negates the pure tensor. -/
@[simp] theorem neg_tmul (m : M) (n : N) : tmul R H (-m) n = -tmul R H m n :=
  (tensorEquiv R H M N).injective (by simp [TensorProduct.neg_tmul])

/-- Negating the second factor negates the pure tensor. -/
@[simp] theorem tmul_neg (m : M) (n : N) : tmul R H m (-n) = -tmul R H m n :=
  (tensorEquiv R H M N).injective (by simp [TensorProduct.tmul_neg])

end AddCommGroup

end Action

section Coherence

variable (R H M N P : Type*) [CommSemiring R] [Semiring H] [Bialgebra R H]
  [AddCommMonoid M] [Module R M] [Module H M] [IsScalarTower R H M]
  [AddCommMonoid N] [Module R N] [Module H N] [IsScalarTower R H N]
  [AddCommMonoid P] [Module R P] [Module H P] [IsScalarTower R H P]

/-- The left-nested coproduct action on a pure triple tensor, reassociated, is the action of
the reassociated iterated coproduct. -/
theorem assoc_tensorPairAction_left (m : M) (n : N) (p : P) (t : H ⊗[R] H) :
    TensorProduct.assoc R M N P
        (TensorProduct.congr (tensorEquiv R H M N) (LinearEquiv.refl R P)
          (tensorPairAction R (Tensor R H M N) P t (tmul R H m n ⊗ₜ[R] p))) =
      TensorProduct.map ((LinearMap.toSpanSingleton H M m).restrictScalars R)
        (TensorProduct.map ((LinearMap.toSpanSingleton H N n).restrictScalars R)
          ((LinearMap.toSpanSingleton H P p).restrictScalars R))
        (TensorProduct.assoc R H H H (Coalgebra.comul.rTensor H t)) := by
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => simp only [map_add, LinearMap.add_apply, ht, hu]
  | tmul a b =>
    simp only [tensorPairAction_tmul, TensorProduct.congr_tmul, LinearMap.rTensor_tmul,
      LinearEquiv.refl_apply, tensorEquiv_smul, tensorEquiv_tmul, tensorAction_apply]
    induction Coalgebra.comul (R := R) a using TensorProduct.inductionOn with
    | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, hs, hs']
    | tmul c d => simp

/-- The right-nested coproduct action on a pure triple tensor is the action of the iterated
coproduct. -/
theorem tensorPairAction_right (m : M) (n : N) (p : P) (t : H ⊗[R] H) :
    TensorProduct.congr (LinearEquiv.refl R M) (tensorEquiv R H N P)
        (tensorPairAction R M (Tensor R H N P) t (m ⊗ₜ[R] tmul R H n p)) =
      TensorProduct.map ((LinearMap.toSpanSingleton H M m).restrictScalars R)
        (TensorProduct.map ((LinearMap.toSpanSingleton H N n).restrictScalars R)
          ((LinearMap.toSpanSingleton H P p).restrictScalars R))
        (Coalgebra.comul.lTensor H t) := by
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => simp only [map_add, LinearMap.add_apply, ht, hu]
  | tmul a b =>
    simp only [tensorPairAction_tmul, TensorProduct.congr_tmul, LinearMap.lTensor_tmul,
      LinearEquiv.refl_apply, tensorEquiv_smul, tensorEquiv_tmul, tensorAction_apply]
    induction Coalgebra.comul (R := R) b using TensorProduct.inductionOn with
    | add s s' hs hs' =>
      simp only [map_add, LinearMap.add_apply, TensorProduct.tmul_add, hs, hs']
    | tmul c d => simp

/-- The underlying `R`-linear associativity equivalence of coproduct tensor products. -/
private noncomputable def assocAux :
    Tensor R H (Tensor R H M N) P ≃ₗ[R] Tensor R H M (Tensor R H N P) :=
  (tensorEquiv R H (Tensor R H M N) P).trans <|
    (TensorProduct.congr (tensorEquiv R H M N) (LinearEquiv.refl R P)).trans <|
      (TensorProduct.assoc R M N P).trans <|
        (TensorProduct.congr (LinearEquiv.refl R M) (tensorEquiv R H N P)).symm.trans
          (tensorEquiv R H M (Tensor R H N P)).symm

private theorem assocAux_tmul (m : M) (n : N) (p : P) :
    assocAux R H M N P (tmul R H (tmul R H m n) p) = tmul R H m (tmul R H n p) := by
  simp [assocAux]

private theorem assocAux_smul (h : H) (x : Tensor R H (Tensor R H M N) P) :
    assocAux R H M N P (h • x) = h • assocAux R H M N P x := by
  induction x using Tensor.inductionOn with
  | hadd x y hx hy => simp only [smul_add, map_add, hx, hy]
  | htmul y p =>
    induction y using Tensor.inductionOn with
    | hadd y z hy hz => simp only [add_tmul, smul_add, map_add, hy, hz]
    | htmul m n =>
      rw [assocAux_tmul]
      apply (tensorEquiv R H M (Tensor R H N P)).injective
      apply (TensorProduct.congr (LinearEquiv.refl R M) (tensorEquiv R H N P)).injective
      have hl := assoc_tensorPairAction_left R H M N P m n p (Coalgebra.comul h)
      have hr := tensorPairAction_right R H M N P m n p (Coalgebra.comul h)
      simp only [Coalgebra.coassoc_apply] at hl
      simp only [assocAux, LinearEquiv.trans_apply, tensorEquiv_smul, tensorAction_apply,
        tensorEquiv_tmul, LinearEquiv.apply_symm_apply]
      rw [← hr] at hl
      exact hl

/-- The associativity equivalence of coproduct tensor products. It is `H`-linear because the
coproduct is coassociative. -/
noncomputable def assoc :
    Tensor R H (Tensor R H M N) P ≃ₗ[H] Tensor R H M (Tensor R H N P) where
  __ := assocAux R H M N P
  map_smul' := assocAux_smul R H M N P

/-- Underneath, the associativity equivalence is the associativity equivalence of native
tensor products. -/
theorem tensorEquiv_assoc (x : Tensor R H (Tensor R H M N) P) :
    tensorEquiv R H M (Tensor R H N P) (assoc R H M N P x) =
      TensorProduct.map LinearMap.id (tensorEquiv R H N P).symm.toLinearMap
        (TensorProduct.assoc R M N P
          (TensorProduct.map (tensorEquiv R H M N).toLinearMap LinearMap.id
            (tensorEquiv R H (Tensor R H M N) P x))) := by
  simp [assoc, assocAux, TensorProduct.congr]

/-- The associativity equivalence of coproduct tensor products is that of native ones, with the
inner tensor products made native on both sides. -/
theorem lTensor_tensorEquiv_assoc (x : Tensor R H (Tensor R H M N) P) :
    (tensorEquiv R H N P).toLinearMap.lTensor M
        (tensorEquiv R H M (Tensor R H N P) (assoc R H M N P x)) =
      TensorProduct.assoc R M N P ((tensorEquiv R H M N).toLinearMap.rTensor P
        (tensorEquiv R H (Tensor R H M N) P x)) := by
  rw [tensorEquiv_assoc, LinearMap.lTensor, LinearMap.rTensor, ← LinearMap.comp_apply,
    ← TensorProduct.map_comp, LinearEquiv.comp_symm, LinearMap.id_comp, TensorProduct.map_id,
    LinearMap.id_apply]

/-- The inverse of the associativity equivalence of coproduct tensor products is that of native
ones, with the inner tensor products made native on both sides. -/
theorem rTensor_tensorEquiv_assoc_symm (x : Tensor R H M (Tensor R H N P)) :
    (tensorEquiv R H M N).toLinearMap.rTensor P
        (tensorEquiv R H (Tensor R H M N) P ((assoc R H M N P).symm x)) =
      (TensorProduct.assoc R M N P).symm ((tensorEquiv R H N P).toLinearMap.lTensor M
        (tensorEquiv R H M (Tensor R H N P) x)) := by
  rw [LinearEquiv.eq_symm_apply, ← lTensor_tensorEquiv_assoc, LinearEquiv.apply_symm_apply]

variable {M N P}

/-- The associativity equivalence reassociates pure tensors. -/
@[simp] theorem assoc_tmul (m : M) (n : N) (p : P) :
    assoc R H M N P (tmul R H (tmul R H m n) p) = tmul R H m (tmul R H n p) :=
  assocAux_tmul R H M N P m n p

/-- The inverse associativity equivalence reassociates pure tensors. -/
@[simp] theorem assoc_symm_tmul (m : M) (n : N) (p : P) :
    (assoc R H M N P).symm (tmul R H m (tmul R H n p)) = tmul R H (tmul R H m n) p := by
  rw [LinearEquiv.symm_apply_eq, assoc_tmul]

/-- On native threefold tensor products, `assoc` is the native associativity equivalence. -/
theorem congr_tensorEquiv_assoc (x : Tensor R H (Tensor R H M N) P) :
    TensorProduct.congr (LinearEquiv.refl R M) (tensorEquiv R H N P)
        (tensorEquiv R H M (Tensor R H N P) (assoc R H M N P x)) =
      TensorProduct.assoc R M N P
        (TensorProduct.congr (tensorEquiv R H M N) (LinearEquiv.refl R P)
          (tensorEquiv R H (Tensor R H M N) P x)) := by
  rw [tensorEquiv_assoc]
  exact LinearEquiv.apply_symm_apply _ _

/-- On native threefold tensor products, `assoc.symm` is the inverse native associativity
equivalence. -/
theorem congr_tensorEquiv_assoc_symm (y : Tensor R H M (Tensor R H N P)) :
    TensorProduct.congr (tensorEquiv R H M N) (LinearEquiv.refl R P)
        (tensorEquiv R H (Tensor R H M N) P ((assoc R H M N P).symm y)) =
      (TensorProduct.assoc R M N P).symm
        (TensorProduct.congr (LinearEquiv.refl R M) (tensorEquiv R H N P)
          (tensorEquiv R H M (Tensor R H N P) y)) := by
  rw [LinearEquiv.eq_symm_apply, ← congr_tensorEquiv_assoc, LinearEquiv.apply_symm_apply]

/-- The associativity equivalence sends the vectors `(x ⊗ y) ⊗ z` with `x ∈ s`, `y ∈ t` and `z ∈ u`
to the vectors `x ⊗ (y ⊗ z)`. -/
theorem assoc_image_image2_tmul (s : Set M) (t : Set N) (u : Set P) :
    assoc R H M N P '' Set.image2 (tmul R H) (Set.image2 (tmul R H) s t) u =
      Set.image2 (tmul R H) s (Set.image2 (tmul R H) t u) := by
  rw [Set.image_image2]
  exact Set.image2_assoc fun x y z => assoc_tmul R H x y z

section Naturality

variable {M' N' P' : Type*}
  [AddCommMonoid M'] [Module R M'] [Module H M'] [IsScalarTower R H M']
  [AddCommMonoid N'] [Module R N'] [Module H N'] [IsScalarTower R H N']
  [AddCommMonoid P'] [Module R P'] [Module H P'] [IsScalarTower R H P']

/-- On native threefold tensor products, tensoring an intertwiner `g` of the inner factor with
the identity on the left is `LinearMap.lTensor` of its native form `G`. -/
theorem congr_tensorEquiv_tensorMap_lTensor (g : Tensor R H M N →ₗ[H] Tensor R H M' N')
    (G : M ⊗[R] N →ₗ[R] M' ⊗[R] N')
    (hg : ∀ y, tensorEquiv R H M' N' (g y) = G (tensorEquiv R H M N y))
    (w : Tensor R H P (Tensor R H M N)) :
    TensorProduct.congr (LinearEquiv.refl R P) (tensorEquiv R H M' N')
        (tensorEquiv R H P _ (tensorMap R H LinearMap.id g w)) =
      G.lTensor P (TensorProduct.congr (LinearEquiv.refl R P) (tensorEquiv R H M N)
        (tensorEquiv R H P _ w)) := by
  induction w using Tensor.inductionOn with
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | htmul p y => simp [hg]

/-- On native threefold tensor products, tensoring an intertwiner `g` of the inner factor with
the identity on the right is `LinearMap.rTensor` of its native form `G`. -/
theorem congr_tensorEquiv_tensorMap_rTensor (g : Tensor R H M N →ₗ[H] Tensor R H M' N')
    (G : M ⊗[R] N →ₗ[R] M' ⊗[R] N')
    (hg : ∀ y, tensorEquiv R H M' N' (g y) = G (tensorEquiv R H M N y))
    (w : Tensor R H (Tensor R H M N) P) :
    TensorProduct.congr (tensorEquiv R H M' N') (LinearEquiv.refl R P)
        (tensorEquiv R H _ P (tensorMap R H g LinearMap.id w)) =
      G.rTensor P (TensorProduct.congr (tensorEquiv R H M N) (LinearEquiv.refl R P)
        (tensorEquiv R H _ P w)) := by
  induction w using Tensor.inductionOn with
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | htmul y p => simp [hg]

/-- The associativity equivalence is natural in all three module factors. -/
theorem tensorMap_tensorMap_comp_assoc (f : M →ₗ[H] M') (g : N →ₗ[H] N') (h : P →ₗ[H] P') :
    (tensorMap R H f (tensorMap R H g h)).comp (assoc R H M N P).toLinearMap =
      (assoc R H M' N' P').toLinearMap.comp (tensorMap R H (tensorMap R H f g) h) := by
  refine Tensor.ext fun x _ => ?_
  induction x using Tensor.inductionOn with
  | htmul m n => simp
  | hadd _ _ hx hy => simp only [add_tmul, map_add, hx, hy]

/-- Pointwise naturality of the associativity equivalence with respect to `tensorMap`. -/
theorem tensorMap_tensorMap_assoc (f : M →ₗ[H] M') (g : N →ₗ[H] N') (h : P →ₗ[H] P')
    (x : Tensor R H (Tensor R H M N) P) :
    tensorMap R H f (tensorMap R H g h) (assoc R H M N P x) =
      assoc R H M' N' P' (tensorMap R H (tensorMap R H f g) h x) :=
  LinearMap.congr_fun (tensorMap_tensorMap_comp_assoc R H f g h) x

/-- The inverse associativity equivalence is natural in all three module factors. -/
theorem tensorMap_tensorMap_comp_assoc_symm (f : M →ₗ[H] M') (g : N →ₗ[H] N') (h : P →ₗ[H] P') :
    (tensorMap R H (tensorMap R H f g) h).comp (assoc R H M N P).symm.toLinearMap =
      (assoc R H M' N' P').symm.toLinearMap.comp (tensorMap R H f (tensorMap R H g h)) := by
  refine Tensor.ext fun _ x => ?_
  induction x using Tensor.inductionOn with
  | htmul n p => simp
  | hadd _ _ hx hy => simp only [tmul_add, map_add, hx, hy]

/-- Pointwise naturality of the inverse associativity equivalence with respect to `tensorMap`. -/
theorem tensorMap_tensorMap_assoc_symm (f : M →ₗ[H] M') (g : N →ₗ[H] N') (h : P →ₗ[H] P')
    (x : Tensor R H M (Tensor R H N P)) :
    tensorMap R H (tensorMap R H f g) h ((assoc R H M N P).symm x) =
      (assoc R H M' N' P').symm (tensorMap R H f (tensorMap R H g h) x) :=
  LinearMap.congr_fun (tensorMap_tensorMap_comp_assoc_symm R H f g h) x

end Naturality

section Pentagon

variable (M N P) (Q : Type*) [AddCommMonoid Q] [Module R Q] [Module H Q] [IsScalarTower R H Q]

/-- Mac Lane's pentagon identity for the coproduct tensor associativity equivalence: the two
ways of reassociating `((M ⊗ N) ⊗ P) ⊗ Q` into `M ⊗ (N ⊗ (P ⊗ Q))` agree. -/
theorem assoc_pentagon :
    (assoc R H (Tensor R H M N) P Q).trans (assoc R H M N (Tensor R H P Q)) =
      ((tensorCongr R H (assoc R H M N P) (LinearEquiv.refl H Q)).trans
        (assoc R H M (Tensor R H N P) Q)).trans
        (tensorCongr R H (LinearEquiv.refl H M) (assoc R H N P Q)) := by
  refine LinearEquiv.toLinearMap_injective (Tensor.ext fun x _ => ?_)
  induction x using Tensor.inductionOn with
  | hadd _ _ hx hy => simp only [add_tmul, map_add, hx, hy]
  | htmul y _ =>
    induction y using Tensor.inductionOn with
    | hadd _ _ hy hz => simp only [add_tmul, map_add, hy, hz]
    | htmul m n => simp

variable {M N P Q}

/-- Pointwise form of Mac Lane's pentagon identity for `BialgebraModule.assoc`. -/
theorem assoc_pentagon_apply (x : Tensor R H (Tensor R H (Tensor R H M N) P) Q) :
    assoc R H M N (Tensor R H P Q) (assoc R H (Tensor R H M N) P Q x) =
      tensorMap R H LinearMap.id (assoc R H N P Q).toLinearMap
        (assoc R H M (Tensor R H N P) Q
          (tensorMap R H (assoc R H M N P).toLinearMap LinearMap.id x)) :=
  LinearEquiv.congr_fun (assoc_pentagon R H M N P Q) x

end Pentagon

end Coherence

section Trivial

/-- The base semiring `R`, with a separate carrier for the action of `H` through its counit.

This trivial module is the unit for the coproduct tensor product. As for `Tensor`, the base
action is restriction of the `H`-action along the algebra map, and `trivialEquiv` identifies
it with the native action of `R` on itself. -/
def Trivial (R _H : Type*) := R

noncomputable instance (R H : Type*) [CommSemiring R] : AddCommMonoid (Trivial R H) :=
  inferInstanceAs (AddCommMonoid R)

noncomputable instance (R H : Type*) [CommRing R] : AddCommGroup (Trivial R H) :=
  inferInstanceAs (AddCommGroup R)

variable (R H : Type*) [CommSemiring R] [Semiring H] [Bialgebra R H]

/-- The action of `H` on the trivial module, through the counit. -/
@[no_expose] noncomputable instance : Module H (Trivial R H) :=
  (Module.compHom R (Bialgebra.counitAlgHom R H).toRingHom : Module H R)

/-- The base action on the trivial module is restriction of the counit action along the
algebra map. -/
noncomputable instance (priority := 1100) : Module R (Trivial R H) :=
  Module.compHom (Trivial R H) (algebraMap R H)

/-- The counit module is compatible with its base scalar action. -/
instance : IsScalarTower R H (Trivial R H) := IsScalarTower.of_compHom R H (Trivial R H)

/-- The underlying `R`-linear identification of the trivial module with `R`. -/
noncomputable def trivialEquiv : Trivial R H ≃ₗ[R] R :=
  let e : Trivial R H ≃+ R := AddEquiv.refl _
  e.toLinearEquiv fun r x => by
    -- The base action on `Trivial R H` is defined by `Module.compHom` twice, so `r • x`
    -- unfolds to multiplication by the counit of `algebraMap R H r`; no lemma states this.
    change Coalgebra.counit (R := R) (algebraMap R H r) * e x = r • e x
    rw [Bialgebra.counit_algebraMap, smul_eq_mul]

/-- An element of `H` acts on the trivial module by multiplication by its counit. -/
@[simp]
theorem trivialEquiv_smul (h : H) (x : Trivial R H) :
    trivialEquiv R H (h • x) = Coalgebra.counit (R := R) h * trivialEquiv R H x := by rfl

/-- The trivial module is finite over the base. -/
instance : Module.Finite R (Trivial R H) :=
  Module.Finite.of_surjective (trivialEquiv R H).symm.toLinearMap
    (trivialEquiv R H).symm.surjective

/-- The counit, as an `H`-linear map from the regular module `H` to the trivial module. -/
noncomputable def counitMap : H →ₗ[H] Trivial R H where
  toFun h := (trivialEquiv R H).symm (Coalgebra.counit h)
  map_add' _ _ := by rw [map_add, map_add]
  map_smul' h x := (trivialEquiv R H).injective <| by
    rw [trivialEquiv_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      smul_eq_mul, RingHom.id_apply, Bialgebra.counit_mul]

/-- Underneath, `counitMap` is the counit. -/
@[simp]
theorem trivialEquiv_counitMap (h : H) :
    trivialEquiv R H (counitMap R H h) = Coalgebra.counit (R := R) h :=
  (trivialEquiv R H).apply_symm_apply _

variable (M : Type*) [AddCommMonoid M] [Module R M] [Module H M] [IsScalarTower R H M]

/-- On a pure tensor with a trivial factor, the coproduct action is the counit contraction
followed by the action on the other factor. -/
private theorem lid_tensorPairAction (r : Trivial R H) (m : M) (t : H ⊗[R] H) :
    TensorProduct.lid R M
        (TensorProduct.congr (trivialEquiv R H) (LinearEquiv.refl R M)
          (tensorPairAction R (Trivial R H) M t (r ⊗ₜ[R] m))) =
      trivialEquiv R H r •
        TensorProduct.lid R H (Coalgebra.counit.rTensor H t) • m := by
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => simp only [map_add, LinearMap.add_apply, ht, hu, add_smul, smul_add]
  | tmul a b => simp [mul_smul, smul_comm (Coalgebra.counit (R := R) a)]

/-- The underlying `R`-linear left unit equivalence of the coproduct tensor product. -/
private noncomputable def lidAux : Tensor R H (Trivial R H) M ≃ₗ[R] M :=
  (tensorEquiv R H (Trivial R H) M).trans <|
    (TensorProduct.congr (trivialEquiv R H) (LinearEquiv.refl R M)).trans (TensorProduct.lid R M)

private theorem lidAux_smul (h : H) (x : Tensor R H (Trivial R H) M) :
    lidAux R H M (h • x) = h • lidAux R H M x := by
  induction x using Tensor.inductionOn with
  | hadd x y hx hy => simp only [smul_add, map_add, hx, hy]
  | htmul r m =>
    have := lid_tensorPairAction R H M r m (Coalgebra.comul h)
    simp only [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul] at this
    simpa [lidAux, tensorAction_apply, smul_comm h] using this

/-- The left unit equivalence of the coproduct tensor product. It is `H`-linear by the
left counit law. -/
noncomputable def lid : Tensor R H (Trivial R H) M ≃ₗ[H] M where
  __ := lidAux R H M
  map_smul' := lidAux_smul R H M

/-- Underneath, the left unit equivalence is the native left unit equivalence. -/
theorem lid_apply (x : Tensor R H (Trivial R H) M) :
    lid R H M x =
      TensorProduct.lid R M (TensorProduct.map (trivialEquiv R H).toLinearMap LinearMap.id
        (tensorEquiv R H (Trivial R H) M x)) := by
  simp [lid, lidAux, TensorProduct.congr]

/-- On a pure tensor with a trivial factor on the right, the coproduct action is the counit
contraction followed by the action on the other factor. -/
private theorem rid_tensorPairAction (m : M) (r : Trivial R H) (t : H ⊗[R] H) :
    TensorProduct.rid R M
        (TensorProduct.congr (LinearEquiv.refl R M) (trivialEquiv R H)
          (tensorPairAction R M (Trivial R H) t (m ⊗ₜ[R] r))) =
      trivialEquiv R H r •
        TensorProduct.rid R H (Coalgebra.counit.lTensor H t) • m := by
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => simp only [map_add, LinearMap.add_apply, ht, hu, add_smul, smul_add]
  | tmul a b => simp [mul_smul, smul_comm (Coalgebra.counit (R := R) b)]

/-- The underlying `R`-linear right unit equivalence of the coproduct tensor product. -/
private noncomputable def ridAux : Tensor R H M (Trivial R H) ≃ₗ[R] M :=
  (tensorEquiv R H M (Trivial R H)).trans <|
    (TensorProduct.congr (LinearEquiv.refl R M) (trivialEquiv R H)).trans (TensorProduct.rid R M)

private theorem ridAux_smul (h : H) (x : Tensor R H M (Trivial R H)) :
    ridAux R H M (h • x) = h • ridAux R H M x := by
  induction x using Tensor.inductionOn with
  | hadd x y hx hy => simp only [smul_add, map_add, hx, hy]
  | htmul m r =>
    have := rid_tensorPairAction R H M m r (Coalgebra.comul h)
    simp only [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul] at this
    simpa [ridAux, tensorAction_apply, smul_comm h] using this

/-- The right unit equivalence of the coproduct tensor product. It is `H`-linear by the
right counit law. -/
noncomputable def rid : Tensor R H M (Trivial R H) ≃ₗ[H] M where
  __ := ridAux R H M
  map_smul' := ridAux_smul R H M

/-- Underneath, the right unit equivalence is the native right unit equivalence. -/
theorem rid_apply (x : Tensor R H M (Trivial R H)) :
    rid R H M x =
      TensorProduct.rid R M (TensorProduct.map LinearMap.id (trivialEquiv R H).toLinearMap
        (tensorEquiv R H M (Trivial R H) x)) := by
  simp [rid, ridAux, TensorProduct.congr]

variable {M}

/-- The left unit equivalence scales by the trivial factor. -/
@[simp] theorem lid_tmul (r : Trivial R H) (m : M) :
    lid R H M (tmul R H r m) = trivialEquiv R H r • m := by
  simp [lid, lidAux]

/-- The inverse left unit equivalence inserts the unit of the trivial module. -/
@[simp] theorem lid_symm_apply (m : M) :
    (lid R H M).symm m = tmul R H ((trivialEquiv R H).symm 1) m := by
  rw [LinearEquiv.symm_apply_eq, lid_tmul, LinearEquiv.apply_symm_apply, one_smul]

/-- The right unit equivalence scales by the trivial factor. -/
@[simp] theorem rid_tmul (m : M) (r : Trivial R H) :
    rid R H M (tmul R H m r) = trivialEquiv R H r • m := by
  simp [rid, ridAux]

/-- The inverse right unit equivalence inserts the unit of the trivial module. -/
@[simp] theorem rid_symm_apply (m : M) :
    (rid R H M).symm m = tmul R H m ((trivialEquiv R H).symm 1) := by
  rw [LinearEquiv.symm_apply_eq, rid_tmul, LinearEquiv.apply_symm_apply, one_smul]

end Trivial

end TauCeti.BialgebraModule
