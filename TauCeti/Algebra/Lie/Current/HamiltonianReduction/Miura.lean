/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.HamiltonianReduction.DrinfeldSokolov
public import TauCeti.Algebra.Lie.InvariantForm.Basic
public import TauCeti.Algebra.Lie.Killing.CartanRestriction
public import TauCeti.Algebra.Lie.Oper.Miura
public import TauCeti.LinearAlgebra.BilinearForm.Basic
import Mathlib.Algebra.CharZero.Infinite
import TauCeti.Algebra.Lie.Current.HamiltonianReduction.Restriction
import TauCeti.Algebra.Lie.Subalgebra.Complement

/-!
# The Miura transformation is Poisson

Let `𝔤` be a split semisimple Lie algebra over a field `K` of characteristic zero, with split Cartan
subalgebra `H` and principal `sl₂` triple `(2ρ^∨, e, f)`, and let `κ` be a nondegenerate invariant
symmetric form. The Miura transformation sends a connection `d + A dt` with `A ∈ H((t))` to the oper
defined by `d + (f + A) dt`. In terms of the Drinfeld–Sokolov normal form, for a basis `p` of
`ker (ad e)`, it sends `A` to the tuple `q` of Laurent series with `∑ j, q_j ⊗ p_j = t.miura ∂ₜ A`
(`IsSl2Triple.miura`).

This file defines the pullback of functions along the Miura transformation, a continuous
homomorphism `TauCeti.CurrentAlgebra.miuraHom` from the functions on opers to the functions on the
connections for `H`, and proves that it is a Poisson homomorphism
(`TauCeti.CurrentAlgebra.isPoissonHom_miuraHom`). The bracket on the functions on opers is the
Drinfeld–Sokolov bracket `TauCeti.CurrentAlgebra.drinfeldSokolovOperPoisson`. The bracket on the
functions on the connections for `H` is the affine Poisson bracket for the restriction of `κ` to the
abelian Lie algebra `H`. Its values on the coordinates are the constants
`{u_(i,m), u_(i',n)} = δ_(m+n,-2) (1 + n) κ(a i, a i')`, for a basis `a` of `H`
(`TauCeti.CurrentAlgebra.affinePoisson_coord_coord_of_isLieAbelian`), so this is a Heisenberg
bracket.

**Proof.** The connections `d + (f + A) dt` with `A ∈ H((t))` lie in the level set
`d + (f + 𝔟((t))) dt` of the Drinfeld–Sokolov reduction. The Miura homomorphism extends a function
on opers to an invariant function on the level set, and restricts the extension to these
connections. The restriction is Poisson on invariant functions
(`TauCeti.CurrentAlgebra.isPoissonHom_hamiltonianMap_comp_val_normalizer`), because modulo the
constraints every function on connections is a function on the dual of the opposite Borel subalgebra
`H ⊕ 𝔫₋`, and the projection `H ⊕ 𝔫₋ → H` is a homomorphism of Lie algebras which preserves `κ`.

## Main definitions

* `TauCeti.CurrentAlgebra.miuraHom`: pullback of functions along the Miura transformation.

## Main results

* `TauCeti.CurrentAlgebra.evalConnection_miuraHom`,
  `TauCeti.CurrentAlgebra.evalConnection_miuraHom_of_sum_tmul_eq_miura`: the values of the image of
  a function are its values at the Miura transforms.
* `TauCeti.CurrentAlgebra.eq_miuraHom`: this characterizes the Miura homomorphism.
* `TauCeti.CurrentAlgebra.isPoissonHom_hamiltonianMap_killingCartanProjection_comp_val_normalizer`:
  restriction of invariant functions on the level set to the connections `d + (f + A) dt` with
  `A ∈ H((t))` is Poisson.
* `TauCeti.CurrentAlgebra.miuraHom_restrictSlice`: the Miura homomorphism in terms of invariant
  functions on the level set.
* `TauCeti.CurrentAlgebra.isPoissonHom_miuraHom`: the Miura homomorphism is Poisson.

## References

* V. G. Drinfeld and V. V. Sokolov, *Lie algebras and equations of Korteweg–de Vries type*,
  J. Soviet Math. **30** (1985), 1975–2036.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §8.2.1 and §8.3.2.
-/

public section

noncomputable section

open Module
open scoped TensorProduct LaurentSeries

namespace TauCeti.CurrentAlgebra

open LaurentCoordinateAlgebra _root_.LieAlgebra _root_.LieAlgebra.IsKilling

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

variable {ι μ ν K 𝔤 : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [FiniteDimensional K 𝔤] [IsKilling K 𝔤] {H : LieSubalgebra K 𝔤} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H 𝔤] {b : (rootSystem H).Base} (c : Basis ι K 𝔤) (a : Basis μ K H)
  {κ : LinearMap.BilinForm K 𝔤} (hκ : κ.lieInvariant 𝔤) (hκs : κ.IsSymm)
  (hκb : Function.Bijective κ) {e f : 𝔤}
  (t : IsSl2Triple ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤) e f)
  [Fintype ν] (p : Basis ν K (ad K 𝔤 e).ker)

/-- **The Miura homomorphism**: pullback of functions along the Miura transformation, from the
functions of the Drinfeld–Sokolov coordinates of opers to the functions on the connections
`d + A dt` with `A ∈ H((t))`. The value of the image of `u` at `d + A dt` is the value of `u` at the
coordinates of `d + (f + A) dt` (`TauCeti.CurrentAlgebra.evalConnection_miuraHom`).

It is the restriction to these connections of the invariant extension of `u`. The basis `c` of `𝔤`
is only used in the construction: by `TauCeti.CurrentAlgebra.eq_miuraHom` the homomorphism does not
depend on it. -/
def miuraHom : LaurentCoordinateAlgebra ν K →ₐ[K] LaurentCoordinateAlgebra μ K :=
  (hamiltonianMap c a (killingCartanProjection H) (κ f)).comp (extendSlice c hκb t p)

/-- The Miura homomorphism is continuous. -/
theorem continuous_miuraHom : Continuous (miuraHom c a hκb t p) :=
  (continuous_hamiltonianMap ..).comp (continuous_extendSlice c hκb t p)

/-! ### Values of the Miura homomorphism -/

section Values

variable (b) in
/-- The Cartan subalgebra has nonnegative weight. -/
private theorem baseChange_incl_mem_layer_zero {B : Type*} [CommRing B] [Algebra K B]
    (A : B ⊗[K] H) :
    H.incl.toLinearMap.baseChange B A ∈ ((LieFiltration.ofEigenspaceAd K
      ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)).layer 0).baseChange B := by
  rw [ofEigenspaceAd_twoWeylVector_flip_layer_zero_eq_borelSubalgebra]
  induction A using TensorProduct.inductionOn with
  | add A A' h h' => rw [map_add]; exact add_mem h h'
  | tmul s x => exact Submodule.tmul_mem_baseChange_of_mem _ (le_borelSubalgebra H b x.property)

variable {S : Type*} [CommRing S] [Algebra K S]

include hκ in
/-- **The values of the Miura homomorphism**: the value of the image of `u` at `d + A dt`, over any
commutative `K`-algebra, is the value of `u` at the Drinfeld–Sokolov coordinates of
`d + (f + A) dt`. -/
theorem evalConnection_miuraHom (A : S⸨X⸩ ⊗[K] H) (u : LaurentCoordinateAlgebra ν K) :
    evalConnection a (κ.compl₁₂ H.incl.toLinearMap H.incl.toLinearMap) A (miuraHom c a hκb t p u) =
      eval (t.normalFormCoordinates (relativeLaurentSeriesDerivation K S) p
        (1 ⊗ₜ f + H.incl.toLinearMap.baseChange S⸨X⸩ A)) (exists_isPoleBound _) u := by
  rw [miuraHom, AlgHom.comp_apply, evalConnection_hamiltonianMap c a (u := H.incl.toLinearMap)
      fun y x ↦ (hκ.apply_killingCartanProjection y x).symm,
    evalConnection_extendSlice hκb t p
      (by rw [add_sub_cancel_left]; exact baseChange_incl_mem_layer_zero b A)]

include hκ in
/-- **The Miura homomorphism is the pullback along the Miura transformation**: if `q` is the tuple
of coordinates of the Miura transform of `A`, the value of the image of `u` at `d + A dt` is the
value of `u` at `q`. -/
theorem evalConnection_miuraHom_of_sum_tmul_eq_miura {A : S⸨X⸩ ⊗[K] H} {q : ν → S⸨X⸩}
    (hq : ∑ j, q j ⊗ₜ[K] (p j : 𝔤) =
      t.miura (relativeLaurentSeriesDerivation K S) (H.incl.toLinearMap.baseChange S⸨X⸩ A))
    (u : LaurentCoordinateAlgebra ν K) :
    evalConnection a (κ.compl₁₂ H.incl.toLinearMap H.incl.toLinearMap) A (miuraHom c a hκb t p u) =
      eval q (exists_isPoleBound _) u := by
  rw [evalConnection_miuraHom c a hκ hκb t p]
  simp only [t.normalFormCoordinates_eq _ p (q := q)
    (by rw [← t.one_tmul_f_add_miura, ← hq, sliceConnection_def])]

include hκ in
/-- The Miura homomorphism is the only homomorphism whose values are the values at the
Drinfeld–Sokolov coordinates of the connections `d + (f + A) dt`. In particular it does not depend
on the basis `c`. -/
theorem eq_miuraHom {φ : LaurentCoordinateAlgebra ν K →ₐ[K] LaurentCoordinateAlgebra μ K}
    (hφ : ∀ (A : currentAlgebra K H) (u : LaurentCoordinateAlgebra ν K),
      evalConnection a (κ.compl₁₂ H.incl.toLinearMap H.incl.toLinearMap) A (φ u) =
        eval (t.normalFormCoordinates (relativeLaurentSeriesDerivation K K) p
          (1 ⊗ₜ f + H.incl.toLinearMap.baseChange K⸨X⸩ A)) (exists_isPoleBound _) u) :
    φ = miuraHom c a hκb t p :=
  AlgHom.ext fun u ↦ ext_of_forall_evalConnection_eq a (hκ.bijective_compl₁₂_incl hκb) fun A ↦ by
    rw [hφ, evalConnection_miuraHom c a hκ hκb t p]

end Values

/-! ### The Poisson property -/

section Poisson

include t in
/-- An invariant form pairs the element `f` of a principal `sl₂` triple and the negative nilradical
to zero, because `f` is a sum of root vectors for the negatives of simple roots. -/
private theorem apply_f_eq_zero_of_mem_negativeNilradical (hκ : κ.lieInvariant 𝔤) {x : 𝔤}
    (hx : x ∈ negativeNilradical H b) : κ f x = 0 := by
  have hf : f ∈ (rootSpaceSpan H {γ : H.root | b.height γ = -1}).toSubmodule := by
    rw [← b.eigenspace_ad_twoWeylVector_flip_two_mul_eq_rootSpaceSpan (by decide),
      Module.End.mem_eigenspace_iff, ad_apply, t.lie_h_f_nsmul]
    norm_num [two_smul]
  refine hκ.apply_eq_zero_of_mem_rootSpaceSpan_of_neg_notMem hf
    ((mem_negativeNilradical H b x).1 hx) fun α hα hneg ↦ ?_
  have h := one_le_height_of_mem_posRoots (rootSystem H) b (neg_mem_posRoots_of_mem_negRoots b hneg)
  rw [neg_neg, show b.height α = -1 from hα] at h
  omega

include t in
/-- **Restriction of invariant functions to `f + H` is Poisson.** On the functions on the level set
`d + (f + 𝔟((t))) dt` which are invariant under `𝔫((t))`, restriction to the connections
`d + (f + A) dt` with `A ∈ H((t))` is a Poisson homomorphism to the functions on the connections for
`H`. -/
theorem isPoissonHom_hamiltonianMap_killingCartanProjection_comp_val_normalizer :
    PoissonBracket.IsPoissonHom
      ((affinePoisson c hκ hκs).normalizerBracket
        (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f)))
      (affinePoisson a (hκ.compl₁₂ H.incl) (hκs.compl₁₂ H.incl.toLinearMap))
      ((hamiltonianMap c a (killingCartanProjection H) (κ f)).comp (Subalgebra.val _)) := by
  have hab : ∀ x ∈ H.toSubmodule, ∀ y ∈ H.toSubmodule, ⁅x, y⁆ = 0 := fun x hx y hy ↦
    congrArg Subtype.val (trivial_lie_zero H H ⟨x, hx⟩ ⟨y, hy⟩)
  have hH : ∀ x ∈ H.toSubmodule, ∀ y ∈ negativeNilradical H b, ⁅x, y⁆ ∈ negativeNilradical H b :=
    fun x hx y hy ↦ by
      rw [mem_negativeNilradical] at hy ⊢
      exact LieSubmodule.lie_mem _ (x := (⟨x, hx⟩ : H)) hy
  -- The opposite Borel subalgebra `𝔭 = H ⊕ 𝔫₋`, whose brackets lie in `𝔫₋`.
  let 𝔭 := LieSubalgebra.supOfLieMem H.toSubmodule (negativeNilradical H b) hab hH
  have hcod : Codisjoint (positiveNilradical H b).toSubmodule 𝔭.toSubmodule := by
    rw [codisjoint_iff, LieSubalgebra.toSubmodule_supOfLieMem, ← sup_assoc, sup_comm,
      sup_comm (positiveNilradical H b).toSubmodule, ← borelSubalgebra_toSubmodule,
      negativeNilradical_sup_borelSubalgebra_eq_top]
  refine isPoissonHom_hamiltonianMap_comp_val_normalizer (𝔭 := 𝔭) c a f hκ hκs _ _ hcod
    (isCoisotropic_levelIdeal_positiveNilradical b c hκ hκs t.f_mem_ofEigenspaceAd_layer_neg_two)
    (fun x hx ↦ killingCartanProjection_eq_zero_of_mem_positiveNilradical b hx)
    (fun x hx y hy ↦ ?_) (fun x hx y hy ↦ ?_)
    fun x hx y hy ↦ apply_f_eq_zero_of_mem_negativeNilradical t hκ
      (LieSubalgebra.lie_mem_of_mem_supOfLieMem hab hH hx hy)
  · rw [killingCartanProjection_eq_zero_of_mem_negativeNilradical b
      (LieSubalgebra.lie_mem_of_mem_supOfLieMem hab hH hx hy)]
    exact (trivial_lie_zero H H _ _).symm
  · obtain ⟨x, hxH, m, hm, rfl⟩ := Submodule.mem_sup.1 ((LieSubalgebra.mem_supOfLieMem hab hH).1 hx)
    -- `𝔫₋` is orthogonal to `𝔭`.
    have hmy : κ m y = 0 := by
      obtain ⟨y, hyH, n, hn, rfl⟩ :=
        Submodule.mem_sup.1 ((LieSubalgebra.mem_supOfLieMem hab hH).1 hy)
      rw [LieSubalgebra.mem_toSubmodule, mem_negativeNilradical] at hm hn
      rw [map_add, hκ.apply_eq_zero_of_mem_rootSpaceSpan_of_mem_cartan hm hyH, zero_add]
      exact hκ.apply_eq_zero_of_mem_rootSpaceSpan_of_neg_notMem hm hn fun _ hα ↦
        Set.disjoint_left.1 (disjoint_posRoots_negRoots _ b) (neg_mem_posRoots_of_mem_negRoots b hα)
    have hx' : (killingCartanProjection H x : 𝔤) = x :=
      congrArg Subtype.val (killingCartanProjection_coe H ⟨x, hxH⟩)
    rw [LinearMap.compl₁₂_apply, LieHom.coe_toLinearMap, LieSubalgebra.coe_incl,
      hκ.apply_killingCartanProjection, map_add,
      killingCartanProjection_eq_zero_of_mem_negativeNilradical b hm, add_zero, hx', map_add,
      LinearMap.add_apply, hmy, add_zero]

/-- **The Miura homomorphism in terms of invariant functions**: for a function `g` on the level set
which is invariant under `𝔫((t))`, it sends the restriction of `g` to the slice `f + ker (ad e)` to
the restriction of `g` to `f + H`. -/
theorem miuraHom_restrictSlice {g : LaurentCoordinateAlgebra ι K}
    (hg : g ∈ (affinePoisson c hκ hκs).normalizer
      (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f))) :
    miuraHom c a hκb t p (restrictSlice c κ f (fun j ↦ (p j : 𝔤)) g) =
      hamiltonianMap c a (killingCartanProjection H) (κ f) g := by
  have hext := extendSlice_mem_normalizer c hκ hκs hκb t p
    (restrictSlice c κ f (fun j ↦ (p j : 𝔤)) g)
  -- The invariant extension of the restriction of `g` agrees with `g` on the level set.
  have h := (restrictSlice_eq_zero_iff c hκ hκs hκb t p (sub_mem hext hg)).1 (by
    rw [map_sub, restrictSlice_extendSlice, sub_self])
  have h' := RingHom.mem_ker.1 <| levelIdeal_le_ker_hamiltonianMap c a f
    (fun x hx ↦ killingCartanProjection_eq_zero_of_mem_positiveNilradical b hx) h
  exact sub_eq_zero.1 ((map_sub _ _ _).symm.trans h')

/-- **The Miura transformation is Poisson**: the Miura homomorphism is a Poisson homomorphism from
the functions on opers, with the Drinfeld–Sokolov bracket, to the functions on the connections for
the Cartan subalgebra `H`, with the Heisenberg bracket of the restriction of `κ` to `H`. -/
theorem isPoissonHom_miuraHom :
    PoissonBracket.IsPoissonHom (drinfeldSokolovOperPoisson c hκ hκs hκb t p)
      (affinePoisson a (hκ.compl₁₂ H.incl) (hκs.compl₁₂ H.incl.toLinearMap))
      (miuraHom c a hκb t p) := by
  refine PoissonBracket.isPoissonHom_iff.2 fun u₁ u₂ ↦ ?_
  have h₁ := extendSlice_mem_normalizer c hκ hκs hκb t p u₁
  have h₂ := extendSlice_mem_normalizer c hκ hκs hκb t p u₂
  rw [drinfeldSokolovOperPoisson_apply, miuraHom_restrictSlice c a hκ hκs hκb t p
    (PoissonBracket.apply_mem_normalizer _ h₁ h₂)]
  simpa [miuraHom] using (isPoissonHom_hamiltonianMap_killingCartanProjection_comp_val_normalizer
    c a hκ hκs t).map_apply ⟨_, h₁⟩ ⟨_, h₂⟩

end Poisson

end TauCeti.CurrentAlgebra
