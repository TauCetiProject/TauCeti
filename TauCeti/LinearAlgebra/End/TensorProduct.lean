/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Nilpotent.Exp
public import TauCeti.LinearAlgebra.End.LocallyNilpotent
public import TauCeti.LinearAlgebra.End.LocallyNilpotent.Commute
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.LinearAlgebra.Semisimple
import Mathlib.Tactic.NoncommRing

/-!
# Endomorphisms of tensor products

This file establishes semisimplicity and nilpotence properties of tensor-product endomorphisms.
After embedding an unchanged projective factor as a direct summand of a free module, the tensor
product is a direct summand of a direct sum of copies of the original module, and the corresponding
one-sided tensor endomorphism acts componentwise.

## Main declarations

* `Module.End.IsSemisimple.rTensor`: `f ⊗ 1` is semisimple when `f` is.
* `Module.End.IsSemisimple.lTensor`: `1 ⊗ f` is semisimple when `f` is.
* `Module.End.commute_rTensor_lTensor`: one-sided tensor endomorphisms on different factors
  commute.
* `Module.End.IsSemisimple.tensorProduct`: tensor products of semisimple endomorphisms are
  semisimple.
* `IsNilpotent.tensorProduct_map_sub_one`: `TensorProduct.map f g - 1` is nilpotent when
  `f - 1` and `g - 1` are nilpotent.
* `IsNilpotent.tensorProduct_map_exp`: for nilpotent `f` and `g`, the tensor product of their
  exponentials is the exponential of `f ⊗ 1 + 1 ⊗ g`.
* `Module.End.exists_pow_apply_eq_zero_of_tmul`: an endomorphism of a tensor product is locally
  nilpotent if every pure tensor is killed by one of its powers.
* `Module.End.iSup_wordKer_lTensor_eq_top`: the family `1 ⊗ f i` is locally nilpotent when the
  family `f i` is.
* `Module.End.tmul_mem_wordKer_rTensor_add_lTensor`,
  `Module.End.wordKer_rTensor_add_lTensor_eq_top`: if all composites of length `m` of the family
  `f` and of length `n` of the family `g` vanish, then so do those of length `m + n - 1` of the
  family `f i ⊗ 1 + 1 ⊗ g i`.
* `Module.End.exists_pow_rTensor_add_lTensor_apply_eq_zero`: `a ⊗ 1 + 1 ⊗ b` is locally nilpotent
  when `a` and `b` are.
* `LinearMap.exists_pow_lTensor_sub_one_apply_eq_zero`: `1 ⊗ u` is locally unipotent when `u` is.
-/

public section

namespace TauCeti

open Polynomial
open scoped TensorProduct

section

universe u v w

variable {K : Type u} {V : Type v} {W : Type w}

/-- The right-tensor algebra homomorphism sends `f` to `f.rTensor W`. -/
@[simp]
theorem _root_.Module.End.rTensorAlgHom_apply [CommSemiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] (f : _root_.Module.End K V) :
    (_root_.Module.End.rTensorAlgHom K V W) f = f.rTensor W := by
  apply LinearMap.ext
  exact _root_.Module.End.rTensorAlgHom_apply_apply K V W f

/-- The left-tensor algebra homomorphism sends `f` to `f.lTensor V`. -/
@[simp]
theorem _root_.Module.End.lTensorAlgHom_apply [CommSemiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] (f : _root_.Module.End K W) :
    (_root_.Module.End.lTensorAlgHom K W V) f = f.lTensor V := by
  apply LinearMap.ext
  exact _root_.Module.End.lTensorAlgHom_apply_apply K W V f

/-- One-sided tensor endomorphisms acting on different factors commute. -/
theorem _root_.Module.End.commute_rTensor_lTensor [CommSemiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] (f : _root_.Module.End K V)
    (g : _root_.Module.End K W) : Commute (f.rTensor W) (g.lTensor V) := by
  rw [commute_iff_eq, _root_.Module.End.mul_eq_comp, _root_.Module.End.mul_eq_comp]
  exact (LinearMap.rTensor_comp_lTensor V f g).trans
    (LinearMap.lTensor_comp_rTensor V f g).symm

section CommRing

variable [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

section Right

variable [Module.Projective K W]

/-- Tensoring a semisimple endomorphism on the right with the identity of a *free* module
preserves semisimplicity. -/
private theorem _root_.Module.End.isSemisimple_rTensor_of_free {N : Type*} [AddCommGroup N]
    [Module K N]
    [Module.Free K N] {f : _root_.Module.End K V} (hf : f.IsSemisimple) :
    _root_.Module.End.IsSemisimple (f.rTensor N) := by
  classical
  rw [_root_.Module.End.IsSemisimple] at hf ⊢
  let _ : IsSemisimpleModule K[X] (Module.AEval' f) := hf
  -- A basis of `N` splits `V ⊗ N` as a direct sum of copies of `V`, on which `f.rTensor N` acts
  -- as `f` in each coordinate.
  let b := Module.Free.chooseBasis K N
  let E₀ : (V ⊗[K] N) ≃ₗ[K] (Module.Free.ChooseBasisIndex K N →₀ V) :=
    TensorProduct.equivFinsuppOfBasisRight b
  let E₀' : (V ⊗[K] N) ≃ₗ[K]
      (Module.Free.ChooseBasisIndex K N →₀ Module.AEval' f) :=
    E₀.trans (Finsupp.mapRange.linearEquiv (Module.AEval'.of f))
  let E : Module.AEval' (f.rTensor N) ≃ₗ[K[X]]
      (Module.Free.ChooseBasisIndex K N →₀ Module.AEval' f) :=
    LinearEquiv.ofAEval _ E₀' fun x ↦ by
      ext j
      simp only [E₀', LinearEquiv.trans_apply, Finsupp.mapRange.linearEquiv_apply,
        Finsupp.mapRange_apply, smul_apply, Module.AEval'.X_smul_of,
        _root_.Module.End.smul_def]
      induction x using TensorProduct.inductionOn with
      | tmul v m => simp [E₀]
      | add x y hx hy => simp [hx, hy]
  exact IsSemisimpleModule.congr E

/-- Tensoring a semisimple endomorphism on the right with an identity endomorphism preserves
semisimplicity. -/
theorem _root_.Module.End.IsSemisimple.rTensor {f : _root_.Module.End K V} (hf : f.IsSemisimple) :
    _root_.Module.End.IsSemisimple (f.rTensor W) := by
  -- Split `W` off a free module `M`; the free case then transfers back along `i.lTensor V`.
  obtain ⟨M, _, _, _, i, s, his⟩ :=
    (Module.Projective.iff_split (R := K) (P := W)).mp inferInstance
  -- `iff_split` only supplies `AddCommMonoid M`; over a ring the module structure promotes it.
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup K
  refine Module.End.IsSemisimple.of_injective (Module.End.isSemisimple_rTensor_of_free (N := M) hf)
    (i.lTensor V) ?_ ?_
  · apply LinearMap.injective_of_comp_eq_id (i.lTensor V) (s.lTensor V)
    rw [← LinearMap.lTensor_comp, his, LinearMap.lTensor_id]
  · exact (LinearMap.lTensor_comp_rTensor V f i).trans
      (LinearMap.rTensor_comp_lTensor V f i).symm

end Right

section Left

variable [Module.Projective K V]

/-- Tensoring a semisimple endomorphism on the left with an identity endomorphism preserves
semisimplicity. -/
theorem _root_.Module.End.IsSemisimple.lTensor {f : _root_.Module.End K W} (hf : f.IsSemisimple) :
    _root_.Module.End.IsSemisimple (f.lTensor V) := by
  exact ((TensorProduct.comm K V W).isSemisimple_iff (f.lTensor V) (f.rTensor V)
    (LinearMap.rTensor_comp_comm f).symm).mpr
      (Module.End.IsSemisimple.rTensor (W := V) hf)

end Left

end CommRing

section CommSemiring

variable [CommSemiring K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- If `f - 1` and `g - 1` are nilpotent, then `TensorProduct.map f g - 1` is nilpotent. -/
theorem _root_.IsNilpotent.tensorProduct_map_sub_one {f : _root_.Module.End K V}
    {g : _root_.Module.End K W} (hf : IsNilpotent (f - 1)) (hg : IsNilpotent (g - 1)) :
    IsNilpotent (TensorProduct.map f g - 1) := by
  let n : _root_.Module.End K (V ⊗[K] W) := f.rTensor W - 1
  let m : _root_.Module.End K (V ⊗[K] W) := g.lTensor V - 1
  have hn : IsNilpotent n := by
    have hn' := hf.map (_root_.Module.End.rTensorAlgHom K V W)
    rw [map_sub, map_one, Module.End.rTensorAlgHom_apply] at hn'
    exact hn'
  have hm : IsNilpotent m := by
    have hm' := hg.map (_root_.Module.End.lTensorAlgHom K W V)
    rw [map_sub, map_one, Module.End.lTensorAlgHom_apply] at hm'
    exact hm'
  have hab := Module.End.commute_rTensor_lTensor f g
  have hnm : Commute n m := by
    dsimp only [n, m]
    exact (hab.sub_right (Commute.one_right _)).sub_left (Commute.one_left _)
  have hmul : IsNilpotent (n * m) := hnm.isNilpotent_mul_left hm
  have hn_mul : Commute n (n * m) := (Commute.refl n).mul_right hnm
  have hm_mul : Commute m (n * m) := hnm.symm.mul_right (Commute.refl m)
  have hmap : TensorProduct.map f g - 1 = n + m + n * m := by
    rw [← LinearMap.lTensor_comp_rTensor, ← _root_.Module.End.mul_eq_comp]
    dsimp only [n, m]
    noncomm_ring [hab.eq]
  rw [hmap]
  exact Commute.isNilpotent_add (hn_mul.add_left hm_mul)
    (Commute.isNilpotent_add hnm hn hm) hmul

/-- **The exponential of a tensor product**: for nilpotent `f` and `g`, the tensor product of
`exp f` and `exp g` is the exponential of `f ⊗ 1 + 1 ⊗ g`, since `f ⊗ 1` and `1 ⊗ g` are commuting
nilpotent endomorphisms. -/
theorem _root_.IsNilpotent.tensorProduct_map_exp [Module ℚ (_root_.Module.End K V)]
    [Module ℚ (_root_.Module.End K W)] [Module ℚ (_root_.Module.End K (V ⊗[K] W))]
    {f : _root_.Module.End K V} {g : _root_.Module.End K W} (hf : IsNilpotent f)
    (hg : IsNilpotent g) :
    TensorProduct.map (IsNilpotent.exp f) (IsNilpotent.exp g) =
      IsNilpotent.exp (f.rTensor W + g.lTensor V) := by
  rw [IsNilpotent.exp_add_of_commute (Module.End.commute_rTensor_lTensor f g)
    (hf.map (_root_.Module.End.rTensorAlgHom K V W))
    (hg.map (_root_.Module.End.lTensorAlgHom K W V)), ← LinearMap.rTensor_comp_lTensor,
    ← _root_.Module.End.mul_eq_comp]
  congr 1
  · exact IsNilpotent.map_exp hf (_root_.Module.End.rTensorAlgHom K V W)
  · exact IsNilpotent.map_exp hg (_root_.Module.End.lTensorAlgHom K W V)

end CommSemiring

section PerfectField

variable [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [PerfectField K] [FiniteDimensional K V] [FiniteDimensional K W]

/-- The tensor product of two semisimple endomorphisms is semisimple. -/
theorem _root_.Module.End.IsSemisimple.tensorProduct {f : _root_.Module.End K V}
    {g : _root_.Module.End K W}
    (hf : f.IsSemisimple) (hg : g.IsSemisimple) :
    _root_.Module.End.IsSemisimple (TensorProduct.map f g) := by
  rw [← LinearMap.lTensor_comp_rTensor, ← _root_.Module.End.mul_eq_comp]
  exact _root_.Module.End.IsSemisimple.mul_of_commute (Module.End.commute_rTensor_lTensor f g).symm
    (Module.End.IsSemisimple.lTensor hg) (Module.End.IsSemisimple.rTensor hf)

end PerfectField

section LocallyNilpotent

variable [CommSemiring K] [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]

/-- An endomorphism of a tensor product is locally nilpotent if every pure tensor is killed by one
of its powers. -/
theorem _root_.Module.End.exists_pow_apply_eq_zero_of_tmul {D : _root_.Module.End K (V ⊗[K] W)}
    (hD : ∀ x y, ∃ n, (D ^ n) (x ⊗ₜ[K] y) = 0) (t : V ⊗[K] W) : ∃ n, (D ^ n) t = 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => exact hD x y
  | add a b ha hb =>
    obtain ⟨n, hn⟩ := ha
    obtain ⟨m, hm⟩ := hb
    exact ⟨max n m, by rw [map_add, Module.End.pow_map_zero_of_le (le_max_left n m) hn,
      Module.End.pow_map_zero_of_le (le_max_right n m) hm, add_zero]⟩

end LocallyNilpotent

section WordKer

variable [CommSemiring K] [AddCommMonoid V] [Module K V] {ι : Type*}

/-- If `x` is killed by all composites of `d` members of a family `f`, then `w ⊗ x` is killed by
all composites of `d` members of the family `1 ⊗ f i`. -/
theorem _root_.Module.End.tmul_mem_wordKer_lTensor (W : Type*) [AddCommMonoid W] [Module K W]
    {f : ι → _root_.Module.End K V} {d : ℕ} {x : V} (hx : x ∈ Module.End.wordKer f d) (w : W) :
    w ⊗ₜ[K] x ∈ Module.End.wordKer (fun i ↦ (f i).lTensor W) d := by
  induction d generalizing x with
  | zero =>
    rw [Module.End.wordKer_zero, Submodule.mem_bot] at hx ⊢
    rw [hx, TensorProduct.tmul_zero]
  | succ d ih =>
    rw [Module.End.mem_wordKer_succ] at hx ⊢
    exact fun i ↦ by simpa only [LinearMap.lTensor_tmul] using ih (hx i)

/-- **Local nilpotence is preserved by tensoring.** If every vector of `V` is killed by all
sufficiently long composites of members of a family `f`, then every element of `W ⊗ V` is killed
by all sufficiently long composites of members of the family `1 ⊗ f i`. -/
theorem _root_.Module.End.iSup_wordKer_lTensor_eq_top (W : Type*) [AddCommMonoid W] [Module K W]
    {f : ι → _root_.Module.End K V} (hf : ⨆ d, Module.End.wordKer f d = ⊤) :
    ⨆ d, Module.End.wordKer (fun i ↦ (f i).lTensor W) d = ⊤ := by
  rw [Module.End.iSup_wordKer_eq_top_iff] at hf
  refine Submodule.eq_top_iff'.2 fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul w x =>
    obtain ⟨d, hd⟩ := hf x
    exact Submodule.mem_iSup_of_mem d (Module.End.tmul_mem_wordKer_lTensor W hd w)
  | add y z hy hz => exact Submodule.add_mem _ hy hz

/-- If `x` is killed by all composites of `d` members of a family `f`, then `x ⊗ w` is killed by
all composites of `d` members of the family `f i ⊗ 1`. -/
theorem _root_.Module.End.tmul_mem_wordKer_rTensor (W : Type*) [AddCommMonoid W] [Module K W]
    {f : ι → _root_.Module.End K V} {d : ℕ} {x : V} (hx : x ∈ Module.End.wordKer f d) (w : W) :
    x ⊗ₜ[K] w ∈ Module.End.wordKer (fun i ↦ (f i).rTensor W) d :=
  Module.End.map_wordKer_le (fun i ↦ (LinearMap.rTensor_comp_flip_mk W (f i) w).symm) d
    (Submodule.mem_map_of_mem hx)

variable {W : Type*} [AddCommMonoid W] [Module K W] {f : ι → _root_.Module.End K V}
  {g : ι → _root_.Module.End K W} {m n : ℕ}

/-- **Tensor-product nilpotence bound on pure tensors.** If `x` is killed by all composites of
length `m` of `f` and `y` by all composites of length `n` of `g`, then `x ⊗ y` is killed by all
composites of length `m + n - 1` of the family `f i ⊗ 1 + 1 ⊗ g i`. -/
theorem _root_.Module.End.tmul_mem_wordKer_rTensor_add_lTensor {x : V} {y : W}
    (hx : x ∈ Module.End.wordKer f m) (hy : y ∈ Module.End.wordKer g n) :
    x ⊗ₜ[K] y ∈ Module.End.wordKer (fun i ↦ (f i).rTensor W + (g i).lTensor V) (m + n - 1) :=
  Module.End.wordKer_inf_wordKer_le_wordKer_add_of_commute
    (fun i j ↦ Module.End.commute_rTensor_lTensor (f i) (g j)) m n
    ⟨Module.End.tmul_mem_wordKer_rTensor W hx y, Module.End.tmul_mem_wordKer_lTensor V hy x⟩

/-- **Tensor-product nilpotence bound.** If all composites of length `m` of `f` and all composites
of length `n` of `g` vanish, then so do all composites of length `m + n - 1` of the family
`f i ⊗ 1 + 1 ⊗ g i`. -/
theorem _root_.Module.End.wordKer_rTensor_add_lTensor_eq_top (hf : Module.End.wordKer f m = ⊤)
    (hg : Module.End.wordKer g n = ⊤) :
    Module.End.wordKer (fun i ↦ (f i).rTensor W + (g i).lTensor V) (m + n - 1) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    exact Module.End.tmul_mem_wordKer_rTensor_add_lTensor (hf ▸ Submodule.mem_top)
      (hg ▸ Submodule.mem_top)
  | add u v hu hv => exact Submodule.add_mem _ hu hv

/-- **Local nilpotence of `a ⊗ 1 + 1 ⊗ b`.** If `a` and `b` are locally nilpotent endomorphisms of
`V` and `W`, then `a ⊗ 1 + 1 ⊗ b` is a locally nilpotent endomorphism of `V ⊗ W`. -/
theorem _root_.Module.End.exists_pow_rTensor_add_lTensor_apply_eq_zero
    {a : _root_.Module.End K V} {b : _root_.Module.End K W} (ha : ∀ x, ∃ k : ℕ, (a ^ k) x = 0)
    (hb : ∀ y, ∃ k : ℕ, (b ^ k) y = 0) (t : V ⊗[K] W) :
    ∃ k : ℕ, ((a.rTensor W + b.lTensor V) ^ k) t = 0 := by
  refine Module.End.exists_pow_apply_eq_zero_of_tmul (fun x y ↦ ?_) t
  obtain ⟨k, hk⟩ := ha x
  obtain ⟨l, hl⟩ := hb y
  have h := Module.End.tmul_mem_wordKer_rTensor_add_lTensor (f := fun _ : Unit ↦ a)
    (g := fun _ : Unit ↦ b) (m := k) (n := l) (x := x) (y := y)
    (by rwa [Module.End.wordKer_const, LinearMap.mem_ker])
    (by rwa [Module.End.wordKer_const, LinearMap.mem_ker])
  exact ⟨k + l - 1, by rwa [Module.End.wordKer_const, LinearMap.mem_ker] at h⟩

end WordKer

section LocallyUnipotent

variable [CommSemiring K] [AddCommGroup V] [Module K V]

/-- **Local unipotence is preserved by tensoring.** If `u` is a locally unipotent endomorphism of
`V`, then `1 ⊗ u` is a locally unipotent endomorphism of `W ⊗ V`. -/
theorem _root_.LinearMap.exists_pow_lTensor_sub_one_apply_eq_zero (W : Type*) [AddCommGroup W]
    [Module K W] {u : _root_.Module.End K V} (hu : ∀ x, ∃ n : ℕ, ((u - 1) ^ n) x = 0)
    (z : W ⊗[K] V) : ∃ n : ℕ, ((u.lTensor W - 1 : _root_.Module.End K (W ⊗[K] V)) ^ n) z = 0 := by
  have h := Module.End.iSup_wordKer_lTensor_eq_top W (f := fun _ : Unit ↦ u - 1)
    ((Module.End.iSup_wordKer_eq_top_iff _).2 fun x ↦ (hu x).imp fun n hn ↦ by
      rwa [Module.End.wordKer_const, LinearMap.mem_ker])
  obtain ⟨n, hn⟩ := (Module.End.iSup_wordKer_eq_top_iff _).1 h z
  refine ⟨n, ?_⟩
  rwa [Module.End.wordKer_const, LinearMap.mem_ker, LinearMap.lTensor_sub,
    _root_.Module.End.one_eq_id, LinearMap.lTensor_id, ← _root_.Module.End.one_eq_id] at hn

end LocallyUnipotent

end

end TauCeti
