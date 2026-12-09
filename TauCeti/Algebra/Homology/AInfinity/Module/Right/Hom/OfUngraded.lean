/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.ForgetGrading
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.OfUngraded
import TauCeti.Algebra.CharP.NegOnePow
import TauCeti.Algebra.CharP.Two
import TauCeti.LinearAlgebra.Multilinear.Flip

/-!
# Integer gradings of morphisms and homotopies of ungraded `A∞` modules in characteristic two

Over a ring of characteristic two, a morphism of `ℤ`-graded right `A∞` modules over a nonunital DG
algebra `(A, d)` forgets to a morphism of the ungraded modules with the same components
(`TauCeti.AInfinityRightModuleHom.toUngradedAInfinityRightModuleHom`). This file constructs the
converse, as `TauCeti.UngradedAInfinityRightModule.toAInfinityRightModule` does for modules.

A morphism `f` of ungraded `A∞` modules is **integer graded** by integer gradings `ℳ` and `ℳ'` of
its source and target over the grading `𝒜` of `A`
(`TauCeti.UngradedAInfinityRightModuleHom.IsIntGraded`) when its component `f_{n+1}` has
cohomological degree `-n`: for `x` of degree `p` and `aᵢ` of degrees `eᵢ`,
`f_{n+1}(x, a₁, …, aₙ)` has degree `p + e₁ + ⋯ + eₙ - n`. These are the degrees of the components
of a morphism of `ℤ`-graded modules
(`TauCeti.AInfinityRightModuleHom.isIntGraded_toUngradedAInfinityRightModuleHom`). The identity
is integer graded, and so are sums and composites of integer graded morphisms.

When the source and target are integer graded by internal gradings `G` and `G'`, an integer graded
morphism is a morphism of the `ℤ`-graded modules
(`TauCeti.UngradedAInfinityRightModuleHom.toAInfinityRightModuleHom`) with the same components
(`TauCeti.UngradedAInfinityRightModuleHom.component_toAInfinityRightModuleHom`). Its unsuspended
module-morphism equations, the hypothesis of
`TauCeti.AInfinityRightModuleHom.ofComponentEquation`, are the relations of `f`: in characteristic
two every sign is `1`, and over a DG algebra the terms in which the algebra collapses a block of
inputs are the differential and product terms of the ungraded relations
(`TauCeti.IsNonUnitalDGAlgebra.sum_range_sum_Icc_evalNat_replaceBlock_m`). The construction
preserves identities and composites.

Homotopies are treated in the same way. A homotopy between morphisms of ungraded modules is
integer graded (`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.IsIntGraded`) when its component
`h_{n+1}` has degree `-n - 1`, as the components of a homotopy of morphisms of `ℤ`-graded modules
do (`TauCeti.AInfinityRightModuleHom.Homotopy.isIntGraded_toUngradedHomotopy`). An integer graded
homotopy between integer graded morphisms is a homotopy between the graded morphisms
(`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.toGradedHomotopy`), with the same components,
compatibly with the zero homotopy, reversal and concatenation.

This is the comparison of the morphisms of type `A` modules of bordered Floer theory with those of
Tau Ceti's general theory: when the gradings of two bordered type `A` modules and of a morphism
between them admit an integer lift, the morphism becomes a morphism of the general theory
(`TauCeti.LowDimTopology.Bordered.Grading.TypeA.IntegerLift`).

## Main definitions

* `TauCeti.UngradedAInfinityRightModuleHom.IsIntGraded`: the component `f_{n+1}` of a morphism of
  ungraded `A∞` modules has cohomological degree `-n`.
* `TauCeti.UngradedAInfinityRightModuleHom.toAInfinityRightModuleHom`: in characteristic two, an
  integer graded morphism of integer graded modules, as a morphism of `ℤ`-graded right `A∞`
  modules.
* `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.IsIntGraded`: the component `h_{n+1}` of a
  homotopy of ungraded morphisms has cohomological degree `-n - 1`.
* `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.toGradedHomotopy`: in characteristic two, an
  integer graded homotopy as a homotopy of morphisms of `ℤ`-graded modules.

## Main results

* `TauCeti.UngradedAInfinityRightModuleHom.component_toAInfinityRightModuleHom`: the components of
  the graded morphism are those of the ungraded morphism.
* `TauCeti.UngradedAInfinityRightModuleHom.toAInfinityRightModuleHom_id` and
  `TauCeti.UngradedAInfinityRightModuleHom.toAInfinityRightModuleHom_comp`: the construction
  preserves identities and composites.
* `TauCeti.AInfinityRightModuleHom.isIntGraded_toUngradedAInfinityRightModuleHom`: the components
  of a morphism of `ℤ`-graded modules are integer graded.
* `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.component_toGradedHomotopy`,
  `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.toGradedHomotopy_refl`,
  `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.toGradedHomotopy_symm`,
  `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.toGradedHomotopy_trans` and
  `TauCeti.AInfinityRightModuleHom.Homotopy.isIntGraded_toUngradedHomotopy`: the same for
  homotopies, whose zero homotopy, reversal and concatenation are preserved.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Section 2.1 (morphisms of `A∞` modules over `𝔽₂`, with and without gradings).
* B. Keller, *Introduction to A-infinity algebras and modules*, Homology Homotopy Appl. **3**
  (2001), 1–35, Section 4 (morphisms of `ℤ`-graded `A∞` modules and their sign conventions).
-/

public section

open scoped TensorProduct
open _root_.MultilinearMap (evalNat)

namespace TauCeti

variable {R A M N P : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

namespace UngradedAInfinityRightModuleHom

/-! ### Integer gradings -/

section IsIntGraded

variable {d : A →ₗ[R] A} {Mm : UngradedAInfinityRightModule d M}
  {Mm' : UngradedAInfinityRightModule d N} {Mm'' : UngradedAInfinityRightModule d P}

/-- A morphism of ungraded `A∞` right modules is **integer graded** by `ℳ` and `ℳ'` over the grading
`𝒜` of the algebra when its component `f_{n+1}` has cohomological degree `-n`: for `x` of degree
`p` and inputs `aᵢ` of degrees `eᵢ`, `f_{n+1}(x, a₁, …, aₙ)` has degree `p + e₁ + ⋯ + eₙ - n`. So
`f₁` preserves the degree. This is the cohomological `ℤ`-graded counterpart of the homogeneous
morphisms of type `A` modules graded by `G`-sets,
`TauCeti.UngradedAInfinityRightModuleHom.IsHomogeneous`. -/
def IsIntGraded (f : UngradedAInfinityRightModuleHom Mm Mm') (𝒜 : ℤ → Submodule R A)
    (ℳ : ℤ → Submodule R M) (ℳ' : ℤ → Submodule R N) : Prop :=
  ∀ (n : ℕ) (e : Fin n → ℤ) (a : Fin n → A) (p : ℤ) (x : M), (∀ i, a i ∈ 𝒜 (e i)) →
    x ∈ ℳ p → f.map n a x ∈ ℳ' (p + ∑ i, e i - n)

variable {f f' : UngradedAInfinityRightModuleHom Mm Mm'}
  {g : UngradedAInfinityRightModuleHom Mm' Mm''}
  {𝒜 : ℤ → Submodule R A} {ℳ : ℤ → Submodule R M} {ℳ' : ℤ → Submodule R N}
  {ℳ'' : ℤ → Submodule R P}

/-- The definition of an integer graded morphism, unfolded. -/
theorem isIntGraded_iff : f.IsIntGraded 𝒜 ℳ ℳ' ↔
    ∀ (n : ℕ) (e : Fin n → ℤ) (a : Fin n → A) (p : ℤ) (x : M), (∀ i, a i ∈ 𝒜 (e i)) →
      x ∈ ℳ p → f.map n a x ∈ ℳ' (p + ∑ i, e i - n) :=
  Iff.rfl

/-- The component `f_{n+1}` of an integer graded morphism has degree `-n`. -/
theorem IsIntGraded.map_mem (hf : f.IsIntGraded 𝒜 ℳ ℳ') {n : ℕ} {e : Fin n → ℤ} {a : Fin n → A}
    {p : ℤ} {x : M} (ha : ∀ i, a i ∈ 𝒜 (e i)) (hx : x ∈ ℳ p) :
    f.map n a x ∈ ℳ' (p + ∑ i, e i - n) :=
  hf n e a p x ha hx

/-- An integer grading over a grading `𝒜` of the algebra is an integer grading over any smaller
grading `𝒜'`. -/
theorem IsIntGraded.of_le {𝒜' : ℤ → Submodule R A} (hf : f.IsIntGraded 𝒜 ℳ ℳ')
    (h𝒜 : ∀ k, 𝒜' k ≤ 𝒜 k) : f.IsIntGraded 𝒜' ℳ ℳ' :=
  fun _ _ _ _ _ ha hx ↦ hf.map_mem (fun i ↦ h𝒜 _ (ha i)) hx

/-- The sum of two integer graded morphisms is integer graded. -/
theorem IsIntGraded.add (hf : f.IsIntGraded 𝒜 ℳ ℳ') (hf' : f'.IsIntGraded 𝒜 ℳ ℳ') :
    (f + f').IsIntGraded 𝒜 ℳ ℳ' := fun n e a p x ha hx ↦ by
  rw [add_map, _root_.add_apply, LinearMap.add_apply]
  exact add_mem (hf.map_mem ha hx) (hf'.map_mem ha hx)

/-- The identity morphism is integer graded. -/
theorem isIntGraded_id [CharP R 2] : (id Mm).IsIntGraded 𝒜 ℳ ℳ := by
  intro n e a p x ha hx
  match n with
  | 0 => simpa using hx
  | n + 1 =>
    rw [id_map_add_one]
    exact zero_mem _

/-- A sum over `Fin n` splits into the sums over its first `k` and its last `n - k` indices. -/
private theorem sum_fin_eq_add {n : ℕ} (e : Fin n → ℤ) {k : ℕ} (hk : k ≤ n) :
    ∑ i, e i = ∑ i : Fin k, e ⟨i, by omega⟩ + ∑ i : Fin (n - k), e ⟨k + i, by omega⟩ := by
  let e' : ℕ → ℤ := fun i ↦ if h : i < n then e ⟨i, h⟩ else 0
  have h0 : ∑ i, e i = ∑ i ∈ Finset.range n, e' i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [e']
  have h1 : ∑ i : Fin k, e ⟨i, by omega⟩ = ∑ i ∈ Finset.range k, e' i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [e', show (i : ℕ) < n by omega]
  have h2 : ∑ i : Fin (n - k), e ⟨k + i, by omega⟩ = ∑ i ∈ Finset.range (n - k), e' (k + i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ e' (k + i))]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [e', show k + (i : ℕ) < n by omega]
  rw [h0, h1, h2, ← Finset.sum_range_add, Nat.add_sub_cancel' hk]

/-- The composite of integer graded morphisms is integer graded: the component `(g ∘ f)_{n+1}` is a
sum of terms `g_{j+1}(f_{i+1}(x, a₁, …, aᵢ), aᵢ₊₁, …, aₙ)` of degree
`(p + e₁ + ⋯ + eᵢ - i) + eᵢ₊₁ + ⋯ + eₙ - j`. -/
theorem IsIntGraded.comp [CharP R 2] (hg : g.IsIntGraded 𝒜 ℳ' ℳ'') (hf : f.IsIntGraded 𝒜 ℳ ℳ') :
    (g.comp f).IsIntGraded 𝒜 ℳ ℳ'' := by
  intro n e a p x ha hx
  rw [comp_map_apply]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  have h := hg.map_mem (e := fun i : Fin (n - k) ↦ e ⟨k + i, by have := i.isLt; omega⟩)
    (fun i ↦ ha _) (hf.map_mem (e := fun i : Fin k ↦ e ⟨i, by have := i.isLt; omega⟩)
      (fun i ↦ ha _) hx)
  have hk : (k : ℕ) ≤ n := Nat.le_of_lt_succ k.isLt
  convert h using 2
  rw [sum_fin_eq_add e hk]
  push_cast [Nat.cast_sub hk]
  ring

end IsIntGraded

/-! ### The morphism of `ℤ`-graded modules -/

section ToAInfinityRightModuleHom

variable {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]
  {d : A →ₗ[R] A} {Mm : UngradedAInfinityRightModule d M} {Mm' : UngradedAInfinityRightModule d N}
  {Mm'' : UngradedAInfinityRightModule d P}

variable [CharP R 2] (h : IsNonUnitalDGAlgebra 𝒜 d) {G : InternalGrading R M ℤ}
  {G' : InternalGrading R N ℤ} {G'' : InternalGrading R P ℤ} (hG : Mm.IsIntGraded 𝒜 G.piece)
  (hG' : Mm'.IsIntGraded 𝒜 G'.piece) (hG'' : Mm''.IsIntGraded 𝒜 G''.piece)

/-- The relations of a morphism `f` of ungraded `A∞` modules are, in characteristic two, the
unsuspended module-morphism equations of its components between the `ℤ`-graded modules, on all
inputs. -/
private theorem componentEquation_flipLinear (f : UngradedAInfinityRightModuleHom Mm Mm') (n : ℕ)
    (x : M) (e : ℤ) (deg : ℕ → ℤ) (b : ℕ → A) :
    ∑ k ∈ Finset.range (n + 1),
        negOnePowCast R ((k : ℤ) * ((n : ℤ) - k)) •
          evalNat ((Mm'.toAInfinityRightModule h G' hG').m (n - k + 1)
            (evalNat ((f.map k).flipLinear x) b)) (fun j ↦ b (k + j)) =
      ∑ k ∈ Finset.range (n + 1),
          negOnePowCast R (((k : ℤ) + 1) * ((n : ℤ) - k)) •
            evalNat ((f.map (n - k)).flipLinear
              (evalNat ((Mm.toAInfinityRightModule h G hG).m (k + 1) x) b)) (fun j ↦ b (k + j)) +
        ∑ p ∈ Finset.range n, ∑ s ∈ Finset.Icc 1 (n - p),
          negOnePowCast R ((p : ℤ) + 1 + s * ((n : ℤ) - p - s) +
              (2 - s) * (e + ∑ i ∈ Finset.range p, deg i)) •
            evalNat ((f.map (p + 1 + (n - p - s))).flipLinear x)
              (replaceBlock b p s (evalNat (h.toAInfinityAlgebra.m s) fun j ↦ b (p + j))) := by
  simp only [negOnePowCast_smul_eq_self_of_charTwo]
  rw [h.sum_range_sum_Icc_evalNat_replaceBlock_m (fun k ↦ (f.map k).flipLinear x) n b]
  have hrel := AInfinityRightModuleHom.ungradedRelation_eq_sum_evalNat
    (MM := Mm.toAInfinityRightModule h G hG) (NN := Mm'.toAInfinityRightModule h G' hG') f.map
    (fun k ↦ (f.map k).flipLinear)
    (fun k a x ↦ (MultilinearMap.flipLinear_apply_apply (f.map k) x a).symm) n x b
  rw [UngradedAInfinityRightModule.toUngradedAInfinityRightModule_toAInfinityRightModule,
    UngradedAInfinityRightModule.toUngradedAInfinityRightModule_toAInfinityRightModule] at hrel
  -- The relation of length `n` says that the four families of terms sum to zero.
  have h0 := hrel.symm.trans (f.stasheff n (fun i : Fin n ↦ b i) x)
  set S := ∑ k ∈ Finset.range (n + 1), evalNat ((f.map (n - k)).flipLinear
    (evalNat ((Mm.toAInfinityRightModule h G hG).m (k + 1) x) b)) fun j ↦ b (k + j)
  set T := ∑ k ∈ Finset.range (n + 1), evalNat ((Mm'.toAInfinityRightModule h G' hG').m
    (n - k + 1) (evalNat ((f.map k).flipLinear x) b)) fun j ↦ b (k + j)
  set D := ungradedStasheffDiff (fun k ↦ (f.map k).flipLinear x) d n fun i : Fin n ↦ b i
  set Mu := ungradedStasheffMul (fun k ↦ (f.map k).flipLinear x) n fun i : Fin n ↦ b i
  calc T = T + (S + T + D + Mu) := by rw [h0, add_zero]
    _ = S + (D + Mu) + (T + T) := by abel
    _ = S + (D + Mu) := by rw [add_self_eq_zero_of_charTwo R, add_zero]

/-- **An integer graded morphism of integer graded modules is a morphism of `ℤ`-graded modules, in
characteristic two.** Over a ring of characteristic two, let `Mm` and `Mm'` be ungraded `A∞`
modules over a nonunital DG algebra `(A, d)`, integer graded by the pieces of internal gradings
`G` and `G'`, and `f` a morphism between them whose component `f_{n+1}` has degree `-n`. Then `f`
is a morphism of the `ℤ`-graded right `A∞` modules
`TauCeti.UngradedAInfinityRightModule.toAInfinityRightModule` with the same components
(`TauCeti.UngradedAInfinityRightModuleHom.component_toAInfinityRightModuleHom`). -/
noncomputable def toAInfinityRightModuleHom (f : UngradedAInfinityRightModuleHom Mm Mm')
    (hf : f.IsIntGraded 𝒜 G.piece G'.piece) :
    AInfinityRightModuleHom (Mm.toAInfinityRightModule h G hG)
      (Mm'.toAInfinityRightModule h G' hG') :=
  AInfinityRightModuleHom.ofComponentEquation (fun n ↦ (f.map n).flipLinear)
    (fun n x p hx a e ha ↦ by
      rw [UngradedAInfinityRightModule.toAInfinityRightModule_grading] at hx ⊢
      rw [MultilinearMap.flipLinear_apply_apply]
      exact hf.map_mem (fun i ↦ h.mem_toAInfinityAlgebra_grading_piece.1 (ha i)) hx)
    (ungradedTaylorMap f.map)
    (fun n x a ↦ by
      simp only [InternalGrading.koszulTwist_eq_id_of_charTwo, LinearMap.id_apply]
      rw [ungradedTaylorMap_tmul_of_tprod, MultilinearMap.flipLinear_apply_apply])
    (fun n x e _ deg b _ ↦ componentEquation_flipLinear h hG hG' f n x e deg b)

variable {h hG hG'}

/-- The component of the graded morphism built from an integer graded morphism `f`, with `n`
algebra inputs, is the component `f_{n+1}`. -/
@[simp]
theorem component_toAInfinityRightModuleHom (f : UngradedAInfinityRightModuleHom Mm Mm')
    (hf : f.IsIntGraded 𝒜 G.piece G'.piece) (n : ℕ) (x : M) (a : Fin n → A) :
    (f.toAInfinityRightModuleHom h hG hG' hf).component n x a = f.map n a x := by
  rw [toAInfinityRightModuleHom, AInfinityRightModuleHom.component_ofComponentEquation,
    MultilinearMap.flipLinear_apply_apply]

/-- **The construction preserves identities.** -/
@[simp]
theorem toAInfinityRightModuleHom_id :
    (id Mm).toAInfinityRightModuleHom h hG hG isIntGraded_id =
      AInfinityRightModuleHom.id (Mm.toAInfinityRightModule h G hG) := by
  refine AInfinityRightModuleHom.ext_component fun n ↦ ?_
  ext x a
  rw [component_toAInfinityRightModuleHom]
  match n with
  | 0 => rw [id_map_zero, AInfinityRightModuleHom.component_zero_apply,
      AInfinityRightModuleHom.linearPart_id, LinearMap.id_apply]
  | n + 1 =>
    rw [id_map_add_one, AInfinityRightModuleHom.component_id_of_pos _ n.succ_pos]
    simp

/-- **The construction preserves composites.** -/
theorem toAInfinityRightModuleHom_comp (g : UngradedAInfinityRightModuleHom Mm' Mm'')
    (f : UngradedAInfinityRightModuleHom Mm Mm') (hg : g.IsIntGraded 𝒜 G'.piece G''.piece)
    (hf : f.IsIntGraded 𝒜 G.piece G'.piece) :
    (g.comp f).toAInfinityRightModuleHom h hG hG'' (hg.comp hf) =
      (g.toAInfinityRightModuleHom h hG' hG'' hg).comp
        (f.toAInfinityRightModuleHom h hG hG' hf) := by
  refine AInfinityRightModuleHom.ext_component fun n ↦ ?_
  ext x a
  rw [component_toAInfinityRightModuleHom,
    ← AInfinityRightModuleHom.toUngradedAInfinityRightModuleHom_map,
    AInfinityRightModuleHom.toUngradedAInfinityRightModuleHom_comp, comp_map_apply, comp_map_apply]
  simp only [AInfinityRightModuleHom.toUngradedAInfinityRightModuleHom_map,
    component_toAInfinityRightModuleHom]

end ToAInfinityRightModuleHom

/-! ### Homotopies -/

namespace Homotopy

section IsIntGraded

variable {d : A →ₗ[R] A} {Mm : UngradedAInfinityRightModule d M}
  {Mm' : UngradedAInfinityRightModule d N} {f g : UngradedAInfinityRightModuleHom Mm Mm'}
  {H : Homotopy f g} {𝒜 : ℤ → Submodule R A} {ℳ : ℤ → Submodule R M} {ℳ' : ℤ → Submodule R N}

/-- A homotopy between morphisms of ungraded `A∞` right modules is **integer graded** by `ℳ` and
`ℳ'` over the grading `𝒜` of the algebra when its component `h_{n+1}` has cohomological degree
`-n - 1`, one below the components of integer graded morphisms: for `x` of degree `p` and inputs
`aᵢ` of degrees `eᵢ`, `h_{n+1}(x, a₁, …, aₙ)` has degree `p + e₁ + ⋯ + eₙ - n - 1`. This is the
cohomological `ℤ`-graded counterpart of the homogeneous homotopies of type `A` modules graded by
`G`-sets, `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.IsHomogeneous`. -/
def IsIntGraded (H : Homotopy f g) (𝒜 : ℤ → Submodule R A) (ℳ : ℤ → Submodule R M)
    (ℳ' : ℤ → Submodule R N) : Prop :=
  ∀ (n : ℕ) (e : Fin n → ℤ) (a : Fin n → A) (p : ℤ) (x : M), (∀ i, a i ∈ 𝒜 (e i)) →
    x ∈ ℳ p → H.map n a x ∈ ℳ' (p + ∑ i, e i - n - 1)

/-- The definition of an integer graded homotopy, unfolded. -/
theorem isIntGraded_iff : H.IsIntGraded 𝒜 ℳ ℳ' ↔
    ∀ (n : ℕ) (e : Fin n → ℤ) (a : Fin n → A) (p : ℤ) (x : M), (∀ i, a i ∈ 𝒜 (e i)) →
      x ∈ ℳ p → H.map n a x ∈ ℳ' (p + ∑ i, e i - n - 1) :=
  Iff.rfl

/-- The component `h_{n+1}` of an integer graded homotopy has degree `-n - 1`. -/
theorem IsIntGraded.map_mem (hH : H.IsIntGraded 𝒜 ℳ ℳ') {n : ℕ} {e : Fin n → ℤ}
    {a : Fin n → A} {p : ℤ} {x : M} (ha : ∀ i, a i ∈ 𝒜 (e i)) (hx : x ∈ ℳ p) :
    H.map n a x ∈ ℳ' (p + ∑ i, e i - n - 1) :=
  hH n e a p x ha hx

/-- An integer grading over a grading `𝒜` of the algebra is an integer grading over any smaller
grading `𝒜'`. -/
theorem IsIntGraded.of_le {𝒜' : ℤ → Submodule R A} (hH : H.IsIntGraded 𝒜 ℳ ℳ')
    (h𝒜 : ∀ k, 𝒜' k ≤ 𝒜 k) : H.IsIntGraded 𝒜' ℳ ℳ' :=
  fun _ _ _ _ _ ha hx ↦ hH.map_mem (fun i ↦ h𝒜 _ (ha i)) hx

/-- The zero homotopy is integer graded. -/
theorem isIntGraded_refl [CharP R 2] : (refl f).IsIntGraded 𝒜 ℳ ℳ' := fun n _ _ _ _ _ _ ↦ by
  rw [refl_map, Pi.zero_apply, _root_.zero_apply, LinearMap.zero_apply]
  exact zero_mem _

/-- The reverse of an integer graded homotopy is integer graded. -/
theorem IsIntGraded.symm (hH : H.IsIntGraded 𝒜 ℳ ℳ') : H.symm.IsIntGraded 𝒜 ℳ ℳ' :=
  fun _ _ _ _ _ ha hx ↦ by
    rw [symm_map]
    exact hH.map_mem ha hx

/-- The concatenation of integer graded homotopies is integer graded. -/
theorem IsIntGraded.trans [CharP R 2] {k : UngradedAInfinityRightModuleHom Mm Mm'}
    {H' : Homotopy g k} (hH : H.IsIntGraded 𝒜 ℳ ℳ') (hH' : H'.IsIntGraded 𝒜 ℳ ℳ') :
    (H.trans H').IsIntGraded 𝒜 ℳ ℳ' := fun _ _ _ _ _ ha hx ↦ by
  rw [trans_map, _root_.add_apply, LinearMap.add_apply]
  exact add_mem (hH.map_mem ha hx) (hH'.map_mem ha hx)

end IsIntGraded

section ToGradedHomotopy

variable {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]
  {d : A →ₗ[R] A} {Mm : UngradedAInfinityRightModule d M} {Mm' : UngradedAInfinityRightModule d N}
  {f g : UngradedAInfinityRightModuleHom Mm Mm'}
  [CharP R 2] (h : IsNonUnitalDGAlgebra 𝒜 d) {G : InternalGrading R M ℤ}
  {G' : InternalGrading R N ℤ} (hG : Mm.IsIntGraded 𝒜 G.piece) (hG' : Mm'.IsIntGraded 𝒜 G'.piece)
  (hf : f.IsIntGraded 𝒜 G.piece G'.piece) (hg : g.IsIntGraded 𝒜 G.piece G'.piece)

/-- The relations of a homotopy `H` between morphisms of ungraded `A∞` modules are, in
characteristic two, the unsuspended homotopy equations of its components between the graded
morphisms, on all inputs. -/
private theorem componentEquation_flipLinear (H : Homotopy f g) (n : ℕ) (x : M) (e : ℤ)
    (deg : ℕ → ℤ) (b : ℕ → A) :
    evalNat ((f.toAInfinityRightModuleHom h hG hG' hf).component n x) b -
        evalNat ((g.toAInfinityRightModuleHom h hG hG' hg).component n x) b =
      ∑ k ∈ Finset.range (n + 1),
          negOnePowCast R (((k : ℤ) - 1) * ((n : ℤ) - k)) •
            evalNat ((Mm'.toAInfinityRightModule h G' hG').m (n - k + 1)
              (evalNat ((H.map k).flipLinear x) b)) (fun j ↦ b (k + j)) +
        (∑ k ∈ Finset.range (n + 1),
            negOnePowCast R (((k : ℤ) + 1) * ((n : ℤ) - k)) •
              evalNat ((H.map (n - k)).flipLinear
                (evalNat ((Mm.toAInfinityRightModule h G hG).m (k + 1) x) b))
                (fun j ↦ b (k + j)) +
          ∑ p ∈ Finset.range n, ∑ s ∈ Finset.Icc 1 (n - p),
            negOnePowCast R ((p : ℤ) + 1 + s * ((n : ℤ) - p - s) +
                (2 - s) * (e + ∑ i ∈ Finset.range p, deg i)) •
              evalNat ((H.map (p + 1 + (n - p - s))).flipLinear x)
                (replaceBlock b p s (evalNat (h.toAInfinityAlgebra.m s) fun j ↦ b (p + j)))) := by
  simp only [negOnePowCast_smul_eq_self_of_charTwo]
  rw [h.sum_range_sum_Icc_evalNat_replaceBlock_m (fun k ↦ (H.map k).flipLinear x) n b,
    MultilinearMap.evalNat_def, MultilinearMap.evalNat_def, component_toAInfinityRightModuleHom,
    component_toAInfinityRightModuleHom]
  have hrel := AInfinityRightModuleHom.ungradedRelation_eq_sum_evalNat
    (MM := Mm.toAInfinityRightModule h G hG) (NN := Mm'.toAInfinityRightModule h G' hG') H.map
    (fun k ↦ (H.map k).flipLinear)
    (fun k a x ↦ (MultilinearMap.flipLinear_apply_apply (H.map k) x a).symm) n x b
  rw [UngradedAInfinityRightModule.toUngradedAInfinityRightModule_toAInfinityRightModule,
    UngradedAInfinityRightModule.toUngradedAInfinityRightModule_toAInfinityRightModule] at hrel
  -- The relation of length `n` says that the four families of terms sum to `f_{n+1} + g_{n+1}`.
  have h0 := hrel.symm.trans (H.stasheff n (fun i : Fin n ↦ b i) x)
  rw [sub_eq_add_neg, neg_eq_self_of_charTwo R, ← h0]
  abel

/-- **An integer graded homotopy is a homotopy of the graded morphisms, in characteristic two.**
Over a ring of characteristic two, let `f` and `g` be integer graded morphisms between ungraded
`A∞` modules over a nonunital DG algebra `(A, d)`, integer graded by the pieces of internal gradings
`G` and `G'`, and `H` a homotopy between them whose component `h_{n+1}` has degree `-n - 1`. Then
`H` is a homotopy between the morphisms `f.toAInfinityRightModuleHom` and
`g.toAInfinityRightModuleHom` of `ℤ`-graded right `A∞` modules, with the same components
(`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.component_toGradedHomotopy`). This is the
converse of `TauCeti.AInfinityRightModuleHom.Homotopy.toUngradedHomotopy`. -/
noncomputable def toGradedHomotopy (H : Homotopy f g) (hH : H.IsIntGraded 𝒜 G.piece G'.piece) :
    AInfinityRightModuleHom.Homotopy (f.toAInfinityRightModuleHom h hG hG' hf)
      (g.toAInfinityRightModuleHom h hG hG' hg) :=
  AInfinityRightModuleHom.Homotopy.ofComponentEquation (fun n ↦ (H.map n).flipLinear)
    (fun n x p hx a e ha ↦ by
      rw [UngradedAInfinityRightModule.toAInfinityRightModule_grading] at hx ⊢
      rw [MultilinearMap.flipLinear_apply_apply]
      exact hH.map_mem (fun i ↦ h.mem_toAInfinityAlgebra_grading_piece.1 (ha i)) hx)
    (ungradedTaylorMap H.map)
    (fun n x a ↦ by
      simp only [InternalGrading.koszulTwist_eq_id_of_charTwo, LinearMap.id_apply]
      rw [ungradedTaylorMap_tmul_of_tprod, MultilinearMap.flipLinear_apply_apply])
    (fun n x e _ deg b _ ↦ componentEquation_flipLinear h hG hG' hf hg H n x e deg b)

variable {h hG hG' hf hg}

/-- The component of the graded homotopy built from an integer graded homotopy `H`, with `n`
algebra inputs, is the component `h_{n+1}`. -/
@[simp]
theorem component_toGradedHomotopy (H : Homotopy f g) (hH : H.IsIntGraded 𝒜 G.piece G'.piece)
    (n : ℕ) (x : M) (a : Fin n → A) :
    (H.toGradedHomotopy h hG hG' hf hg hH).component n x a = H.map n a x := by
  rw [toGradedHomotopy, AInfinityRightModuleHom.Homotopy.component_ofComponentEquation,
    MultilinearMap.flipLinear_apply_apply]

/-- **The construction sends the zero homotopy to the zero homotopy.** -/
@[simp]
theorem toGradedHomotopy_refl :
    (refl f).toGradedHomotopy h hG hG' hf hf isIntGraded_refl =
      AInfinityRightModuleHom.Homotopy.refl (f.toAInfinityRightModuleHom h hG hG' hf) := by
  refine AInfinityRightModuleHom.Homotopy.ext_component fun n ↦ ?_
  ext x a
  rw [component_toGradedHomotopy, AInfinityRightModuleHom.Homotopy.component_refl, refl_map]
  simp

/-- **The construction preserves reversal of homotopies.** In characteristic two the reversed
graded homotopy, with negated components, has the same components. -/
@[simp]
theorem toGradedHomotopy_symm (H : Homotopy f g) (hH : H.IsIntGraded 𝒜 G.piece G'.piece) :
    H.symm.toGradedHomotopy h hG hG' hg hf hH.symm =
      (H.toGradedHomotopy h hG hG' hf hg hH).symm := by
  refine AInfinityRightModuleHom.Homotopy.ext_component fun n ↦ ?_
  ext x a
  rw [component_toGradedHomotopy, AInfinityRightModuleHom.Homotopy.component_symm,
    LinearMap.neg_apply, _root_.neg_apply, component_toGradedHomotopy, symm_map,
    neg_eq_self_of_charTwo R]

/-- **The construction preserves concatenation of homotopies.** -/
theorem toGradedHomotopy_trans {k : UngradedAInfinityRightModuleHom Mm Mm'}
    (hk : k.IsIntGraded 𝒜 G.piece G'.piece) (H : Homotopy f g) (H' : Homotopy g k)
    (hH : H.IsIntGraded 𝒜 G.piece G'.piece) (hH' : H'.IsIntGraded 𝒜 G.piece G'.piece) :
    (H.trans H').toGradedHomotopy h hG hG' hf hk (hH.trans hH') =
      (H.toGradedHomotopy h hG hG' hf hg hH).trans (H'.toGradedHomotopy h hG hG' hg hk hH') := by
  refine AInfinityRightModuleHom.Homotopy.ext_component fun n ↦ ?_
  ext x a
  rw [component_toGradedHomotopy, AInfinityRightModuleHom.Homotopy.component_trans,
    LinearMap.add_apply, _root_.add_apply, component_toGradedHomotopy, component_toGradedHomotopy,
    trans_map, _root_.add_apply, LinearMap.add_apply]

end ToGradedHomotopy

end Homotopy

end UngradedAInfinityRightModuleHom

namespace AInfinityRightModuleHom

variable {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]
  {d : A →ₗ[R] A} {h : IsNonUnitalDGAlgebra 𝒜 d} [CharP R 2]
  {MM : AInfinityRightModule h.toAInfinityAlgebra M}
  {NN : AInfinityRightModule h.toAInfinityAlgebra N}

/-- **The components of a morphism of `ℤ`-graded modules are integer graded.** In characteristic
two, the ungraded morphism of a morphism of `ℤ`-graded right `A∞` modules over a nonunital DG
algebra is integer graded by the gradings of the modules: `f_{n+1}` has cohomological degree
`-n`. -/
theorem isIntGraded_toUngradedAInfinityRightModuleHom (f : AInfinityRightModuleHom MM NN) :
    f.toUngradedAInfinityRightModuleHom.IsIntGraded 𝒜 MM.grading.piece NN.grading.piece := by
  intro n e a p x ha hx
  rw [toUngradedAInfinityRightModuleHom_map]
  exact f.component_mem_piece n hx a e fun i ↦ h.mem_toAInfinityAlgebra_grading_piece.2 (ha i)

/-- **The components of a homotopy of morphisms of `ℤ`-graded modules are integer graded.** In
characteristic two, the ungraded homotopy of a homotopy of morphisms of `ℤ`-graded right `A∞`
modules over a nonunital DG algebra is integer graded by the gradings of the modules: `h_{n+1}` has
cohomological degree `-n - 1`. -/
theorem Homotopy.isIntGraded_toUngradedHomotopy {f g : AInfinityRightModuleHom MM NN}
    (H : Homotopy f g) :
    H.toUngradedHomotopy.IsIntGraded 𝒜 MM.grading.piece NN.grading.piece := by
  intro n e a p x ha hx
  rw [Homotopy.toUngradedHomotopy_map]
  exact H.component_mem_piece n hx a e fun i ↦ h.mem_toAInfinityAlgebra_grading_piece.2 (ha i)

end AInfinityRightModuleHom

end TauCeti
