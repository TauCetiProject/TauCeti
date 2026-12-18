/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Opposite

/-!
# Morphisms of left `A∞` modules as morphisms over the opposite algebra

A left `A∞` module over an algebra `B`, with operations `m_{n+1} : B^{⊗ n} ⊗ M → M`, is a right
`A∞` module over `Bᵐᵒᵖ` once its algebra inputs are reversed
(`TauCeti.UngradedAInfinityRightModule.ofLeft`). The same reversal applies to morphisms. Let `M`
and `M'` be left modules over `B` with operations `L` and `L'`. A family
`f_{n+1} : B^{⊗ n} ⊗ M → M'` satisfying the relations of a morphism of left modules,

`∑_p f_{p+1}(b₁, …, b_p, m_{n-p+1}(b_{p+1}, …, bₙ, m))`
`  + ∑_p m'_{p+1}(b₁, …, b_p, f_{n-p+1}(b_{p+1}, …, bₙ, m))`
`  + ∑_l f_{n+1}(…, d bₗ, …, m) + ∑_l f_n(…, bₗ bₗ₊₁, …, m) = 0`,

read on reversed, unopposed inputs (`TauCeti.revOpFamily`) is a morphism of the right modules
over `Bᵐᵒᵖ` (`TauCeti.UngradedAInfinityRightModuleHom.ofLeft`). Likewise a family whose left
relations sum to `f_{n+1} + g_{n+1}` is a homotopy between the corresponding morphisms
(`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.ofLeft`). Each kind of term of the relations
over `Bᵐᵒᵖ` is the corresponding term over `B` on the reversed tuple (`TauCeti.sum_comp_op`,
`TauCeti.ungradedStasheffDiff_op`, `TauCeti.ungradedStasheffMul_op`). The modules over `Bᵐᵒᵖ` may
be any whose operations are `L` and `L'` on reversed inputs, not only those built by
`TauCeti.UngradedAInfinityRightModule.ofLeft`, so that the constructions apply to modules whose
definitions are not unfolded.

This is the form in which the left actions of type `AA` bimodules give morphisms of type `A`
modules: twisting a morphism of bimodules on the right by a Maurer–Cartan element gives a morphism
of left modules over the algebra of the left action.

## Main definitions

* `TauCeti.UngradedAInfinityRightModuleHom.ofLeft`: a morphism of left modules over `B` as a
  morphism of right modules over `Bᵐᵒᵖ`.
* `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.ofLeft`: a homotopy of morphisms of left
  modules as a homotopy over `Bᵐᵒᵖ`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer
  homology*, Geom. Topol. **19** (2015), 525–724,
  [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2 (morphisms of type `AA` bimodules) and
  §2.3 (box tensor products of type `AA` bimodules with type `D` structures).
-/

public section

open Finset MulOpposite

namespace TauCeti

namespace UngradedAInfinityRightModuleHom

variable {R B M M' : Type*} [CommRing R] [Ring B] [Algebra R B] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] {dB : B →ₗ[R] B}
  {L : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => B) (M →ₗ[R] M)}
  {L' : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => B) (M' →ₗ[R] M')}
  {Nm : UngradedAInfinityRightModule ((opLinearEquiv R).conj dB) M}
  {Nm' : UngradedAInfinityRightModule ((opLinearEquiv R).conj dB) M'}
  (hNm : ∀ n c, Nm.act n c = L n fun l => unop (c (Fin.rev l)))
  (hNm' : ∀ n c, Nm'.act n c = L' n fun l => unop (c (Fin.rev l)))
  (F : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => B) (M →ₗ[R] M'))

include hNm hNm' in
/-- The left-hand side of the relation of length `n` of a family `F` read over `Bᵐᵒᵖ`, between
modules over `Bᵐᵒᵖ` whose operations are those of left modules `M` and `M'` on reversed inputs, is
the left-hand side of the relation of a morphism of left modules for `F` on the reversed, unopposed
tuple. -/
private theorem relation_op (n : ℕ) (c : Fin n → Bᵐᵒᵖ) (m : M) :
    ∑ k : Fin (n + 1), revOpFamily F (n - k) (fun l => c ⟨k + l, by have := l.isLt; omega⟩)
        (Nm.act k (fun l => c ⟨l, by have := l.isLt; have := k.isLt; omega⟩) m) +
      ∑ k : Fin (n + 1), Nm'.act (n - k) (fun l => c ⟨k + l, by have := l.isLt; omega⟩)
          (revOpFamily F k (fun l => c ⟨l, by have := l.isLt; have := k.isLt; omega⟩) m) +
      ungradedStasheffDiff (revOpFamily F) ((opLinearEquiv R).conj dB) n c m +
      ungradedStasheffMul (revOpFamily F) n c m =
    ∑ p : Fin (n + 1), F p (fun l => unop (c (Fin.rev ⟨l, by omega⟩)))
        (L (n - p) (fun l => unop (c (Fin.rev ⟨p + l, by omega⟩))) m) +
      ∑ p : Fin (n + 1), L' p (fun l => unop (c (Fin.rev ⟨l, by omega⟩)))
        (F (n - p) (fun l => unop (c (Fin.rev ⟨p + l, by omega⟩))) m) +
      ungradedStasheffDiff F dB n (fun l => unop (c (Fin.rev l))) m +
      ungradedStasheffMul F n (fun l => unop (c (Fin.rev l))) m := by
  rw [sum_comp_op F _ (revOpFamily_apply F) L _ hNm,
    sum_comp_op L' _ hNm' F _ (revOpFamily_apply F),
    ungradedStasheffDiff_op _ _ (revOpFamily_apply F), ungradedStasheffMul_op _ _
      (revOpFamily_apply F)]

/-- **A morphism of left `A∞` modules over `B` as a morphism of right `A∞` modules over `Bᵐᵒᵖ`.**
Let `Nm` and `Nm'` be right modules over `Bᵐᵒᵖ` whose operations are those `L` and `L'` of left
modules `M` and `M'` over `B` on reversed inputs, as for
`TauCeti.UngradedAInfinityRightModule.ofLeft`.
If a family `f_{n+1} : B^{⊗ n} ⊗ M → M'` satisfies the relations of a morphism of left modules from
`M` to `M'` (the composites of `f` after the operations of `M` and of the operations of `M'` after
`f`, the differential terms and the product terms sum to zero), then
`f_{n+1}(m, c₁, …, cₙ) = f_{n+1}(unop cₙ, …, unop c₁, m)` is a morphism from `Nm` to `Nm'`. -/
noncomputable def ofLeft
    (hF : ∀ (n : ℕ) (b : Fin n → B) (m : M),
      ∑ p : Fin (n + 1), F p (fun l => b ⟨l, by omega⟩)
          (L (n - p) (fun l => b ⟨p + l, by omega⟩) m) +
        ∑ p : Fin (n + 1), L' p (fun l => b ⟨l, by omega⟩)
          (F (n - p) (fun l => b ⟨p + l, by omega⟩) m) +
        ungradedStasheffDiff F dB n b m + ungradedStasheffMul F n b m = 0) :
    UngradedAInfinityRightModuleHom Nm Nm' where
  map := revOpFamily F
  stasheff n c m := by
    rw [relation_op hNm hNm']
    exact hF n (fun l => unop (c (Fin.rev l))) m

/-- The component `f_{n+1}(·, c₁, …, cₙ)` of a morphism of left modules seen over `Bᵐᵒᵖ` is the
component `f_{n+1}(unop cₙ, …, unop c₁, ·)` of the morphism of left modules. -/
@[simp]
theorem ofLeft_map
    (hF : ∀ (n : ℕ) (b : Fin n → B) (m : M),
      ∑ p : Fin (n + 1), F p (fun l => b ⟨l, by omega⟩)
          (L (n - p) (fun l => b ⟨p + l, by omega⟩) m) +
        ∑ p : Fin (n + 1), L' p (fun l => b ⟨l, by omega⟩)
          (F (n - p) (fun l => b ⟨p + l, by omega⟩) m) +
        ungradedStasheffDiff F dB n b m + ungradedStasheffMul F n b m = 0)
    (n : ℕ) (c : Fin n → Bᵐᵒᵖ) :
    (ofLeft hNm hNm' F hF).map n c = F n fun l => unop (c (Fin.rev l)) :=
  revOpFamily_apply F n c

/-- **A homotopy of morphisms of left `A∞` modules as a homotopy over `Bᵐᵒᵖ`.** Let `Nm` and `Nm'`
be right modules over `Bᵐᵒᵖ` whose operations are those `L` and `L'` of left modules `M` and `M'`
over `B` on reversed inputs, and let `f` and `g` be morphisms from `Nm` to `Nm'` whose components
are those of families `F` and `G` on reversed inputs. If a family `h_{n+1} : B^{⊗ n} ⊗ M → M'` has
left morphism relations summing to `f_{n+1} + g_{n+1}` instead of `0`, then
`h_{n+1}(m, c₁, …, cₙ) = h_{n+1}(unop cₙ, …, unop c₁, m)` is a homotopy between `f` and `g`. -/
noncomputable def Homotopy.ofLeft {f g : UngradedAInfinityRightModuleHom Nm Nm'}
    (hf : ∀ n c, f.map n c = F n fun l => unop (c (Fin.rev l)))
    (G : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => B) (M →ₗ[R] M'))
    (hg : ∀ n c, g.map n c = G n fun l => unop (c (Fin.rev l)))
    (H : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => B) (M →ₗ[R] M'))
    (hH : ∀ (n : ℕ) (b : Fin n → B) (m : M),
      ∑ p : Fin (n + 1), H p (fun l => b ⟨l, by omega⟩)
          (L (n - p) (fun l => b ⟨p + l, by omega⟩) m) +
        ∑ p : Fin (n + 1), L' p (fun l => b ⟨l, by omega⟩)
          (H (n - p) (fun l => b ⟨p + l, by omega⟩) m) +
        ungradedStasheffDiff H dB n b m + ungradedStasheffMul H n b m = F n b m + G n b m) :
    Homotopy f g where
  map := revOpFamily H
  stasheff n c m := by
    rw [relation_op hNm hNm', hf, hg]
    exact hH n (fun l => unop (c (Fin.rev l))) m

/-- The component `h_{n+1}(·, c₁, …, cₙ)` of a homotopy of morphisms of left modules seen over
`Bᵐᵒᵖ` is the component `h_{n+1}(unop cₙ, …, unop c₁, ·)` of the left homotopy. -/
@[simp]
theorem Homotopy.ofLeft_map {f g : UngradedAInfinityRightModuleHom Nm Nm'}
    (hf : ∀ n c, f.map n c = F n fun l => unop (c (Fin.rev l)))
    (G : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => B) (M →ₗ[R] M'))
    (hg : ∀ n c, g.map n c = G n fun l => unop (c (Fin.rev l)))
    (H : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => B) (M →ₗ[R] M'))
    (hH : ∀ (n : ℕ) (b : Fin n → B) (m : M),
      ∑ p : Fin (n + 1), H p (fun l => b ⟨l, by omega⟩)
          (L (n - p) (fun l => b ⟨p + l, by omega⟩) m) +
        ∑ p : Fin (n + 1), L' p (fun l => b ⟨l, by omega⟩)
          (H (n - p) (fun l => b ⟨p + l, by omega⟩) m) +
        ungradedStasheffDiff H dB n b m + ungradedStasheffMul H n b m = F n b m + G n b m)
    (n : ℕ) (c : Fin n → Bᵐᵒᵖ) :
    (Homotopy.ofLeft hNm hNm' F hf G hg H hH).map n c = H n fun l => unop (c (Fin.rev l)) :=
  revOpFamily_apply H n c

end UngradedAInfinityRightModuleHom

end TauCeti
