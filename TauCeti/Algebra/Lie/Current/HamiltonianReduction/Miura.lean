/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.HamiltonianReduction.DrinfeldSokolov
public import TauCeti.Algebra.Lie.InvariantForm.Basic
public import TauCeti.Algebra.Lie.Killing.CartanRestriction
public import TauCeti.Algebra.Lie.Oper.Miura.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Basic
import Mathlib.Algebra.CharZero.Infinite
import TauCeti.Algebra.Lie.Current.HamiltonianReduction.Restriction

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
  restriction to the connections `d + (f + A) dt` with `A ∈ H((t))` is Poisson on the normalizer of
  the ideal of the level set, also for a degenerate form `κ`.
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

-- A Lie algebra with nondegenerate Killing form is finite-dimensional.
attribute [local instance] finite_of_isKilling

variable {ι μ ν K 𝔤 : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [IsKilling K 𝔤] {H : LieSubalgebra K 𝔤} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H 𝔤] {b : (rootSystem H).Base} (c : Basis ι K 𝔤) (a : Basis μ K H)
  {κ : LinearMap.BilinForm K 𝔤} (hκ : κ.lieInvariant 𝔤) (hκs : κ.IsSymm)
  (hκb : Function.Bijective κ) {e f : 𝔤}
  (t : IsSl2Triple ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤) e f)
  [Fintype ν] (p : Basis ν K (ad K 𝔤 e).ker)

/-- **The Miura homomorphism**, from the functions of the Drinfeld–Sokolov coordinates of opers to
the functions on the connections `d + A dt` with `A ∈ H((t))`. It is the composite of the invariant
extension of functions and the substitution `H_x ↦ H_(π x) + κ(f, x₋₁)`, where `π` is the projection
of `𝔤` to `H`. The definition only assumes that `κ` identifies `𝔤` with its dual.

If `κ` is also invariant, the substitution is the restriction of functions to the connections
`d + (f + A) dt`, and the Miura homomorphism is the pullback of functions along the Miura
transformation: the value of the image of `u` at `d + A dt` is the value of `u` at the coordinates
of `d + (f + A) dt` (`TauCeti.CurrentAlgebra.evalConnection_miuraHom`). In this case the
homomorphism does not depend on the basis `c` of `𝔤`, which is only used in the construction
(`TauCeti.CurrentAlgebra.eq_miuraHom`). -/
def miuraHom : LaurentCoordinateAlgebra ν K →ₐ[K] LaurentCoordinateAlgebra μ K :=
  (hamiltonianMap c a (killingCartanProjection H) (κ f)).comp (extendSlice c hκb t p)

/-- The Miura homomorphism applies the substitution `H_x ↦ H_(π x) + κ(f, x₋₁)`, for the projection
`π` of `𝔤` to `H`, to the invariant extension of `u`. If `κ` is invariant, this restricts the
extension to the connections `d + (f + A) dt` with `A ∈ H((t))`. This is not a simp lemma, because
the values of the Miura homomorphism are then better expressed by
`TauCeti.CurrentAlgebra.evalConnection_miuraHom`. -/
theorem miuraHom_apply (u : LaurentCoordinateAlgebra ν K) :
    miuraHom c a hκb t p u =
      hamiltonianMap c a (killingCartanProjection H) (κ f) (extendSlice c hκb t p u) := (rfl)

/-- The Miura homomorphism is continuous. -/
theorem continuous_miuraHom : Continuous (miuraHom c a hκb t p) :=
  (continuous_hamiltonianMap ..).comp (continuous_extendSlice c hκb t p)

/-! ### Values of the Miura homomorphism -/

section Values

variable {S : Type*} [CommRing S] [Algebra K S]

include hκ in
/-- **The values of the Miura homomorphism**: the value of the image of `u` at `d + A dt`, over any
commutative `K`-algebra, is the value of `u` at the Drinfeld–Sokolov coordinates of
`d + (f + A) dt`. -/
theorem evalConnection_miuraHom (A : S⸨X⸩ ⊗[K] H) (u : LaurentCoordinateAlgebra ν K) :
    evalConnection a (κ.compl₁₂ H.incl.toLinearMap H.incl.toLinearMap) A (miuraHom c a hκb t p u) =
      eval (t.normalFormCoordinates (relativeLaurentSeriesDerivation K S) p
        (1 ⊗ₜ f + H.incl.toLinearMap.baseChange S⸨X⸩ A)) (exists_isPoleBound _) u := by
  rw [miuraHom_apply, evalConnection_hamiltonianMap c a (u := H.incl.toLinearMap)
      fun y x ↦ by simp [hκ.apply_killingCartanProjection],
    evalConnection_extendSlice hκb t p (by
      rw [add_sub_cancel_left]
      exact baseChange_incl_mem_ofEigenspaceAd_twoWeylVector_flip_layer_zero b A)]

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

/-- **Restriction to `f + H` is Poisson on the normalizer of the level ideal.** Let `κ` be an
invariant symmetric form, which may be degenerate, and let `f` be in the eigenspace of `ad (2ρ^∨)`
for `-2`, for example the element `f` of a principal `sl₂` triple. Restriction of functions to the
connections `d + (f + A) dt` with `A ∈ H((t))` is a Poisson homomorphism from the normalizer of the
ideal of the level set of the moment map of `𝔫((t))` through `d + f dt` to the functions on the
connections for `H`.

If `κ` is nondegenerate, this level set is `d + (f + 𝔟((t))) dt`
(`TauCeti.CurrentAlgebra.mem_levelSet_positiveNilradical_iff`). -/
theorem isPoissonHom_hamiltonianMap_killingCartanProjection_comp_val_normalizer
    (hf : f ∈ (ad K 𝔤 ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)).eigenspace (-2)) :
    PoissonBracket.IsPoissonHom
      ((affinePoisson c hκ hκs).normalizerBracket
        (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f)))
      (affinePoisson a (hκ.compl₁₂ H.incl) (hκs.compl₁₂ H.incl.toLinearMap))
      ((hamiltonianMap c a (killingCartanProjection H) (κ f)).comp (Subalgebra.val _)) := by
  -- The opposite Borel subalgebra `𝔭 = H ⊕ 𝔫₋` is the Borel subalgebra of the base `-b`.
  let b' := b.map (RootPairing.Equiv.neg (rootSystem H))
  have hcod : Codisjoint (positiveNilradical H b).toSubmodule (borelSubalgebra H b').toSubmodule :=
    negativeNilradical_map_neg H b ▸ (isCompl_negativeNilradical_borelSubalgebra H b').codisjoint
  have hlie {x y : 𝔤} (hx : x ∈ borelSubalgebra H b') (hy : y ∈ borelSubalgebra H b') :=
    lie_mem_positiveNilradical_of_mem_borelSubalgebra_of_mem_borelSubalgebra H b' hx hy
  have hf' : f ∈ positiveNilradical H b' := by
    rw [positiveNilradical_map_neg]
    exact b.eigenspace_ad_twoWeylVector_flip_two_mul_le_negativeNilradical (k := -1) (by decide)
      (by simpa using hf)
  refine isPoissonHom_hamiltonianMap_comp_val_normalizer c a f hκ hκs _ _ hcod
    (isCoisotropic_levelIdeal_positiveNilradical b c hκ hκs
      (LieFiltration.eigenspace_ad_le_ofEigenspaceAd_layer _ le_rfl (by simpa using hf)))
    (fun x hx ↦ killingCartanProjection_eq_zero_of_mem_positiveNilradical b hx)
    (fun x hx y hy ↦ ?_) (fun x hx y hy ↦ ?_)
    fun x hx y hy ↦ hκ.apply_eq_zero_of_mem_positiveNilradical_of_mem_borelSubalgebra b' hf'
      ((borelSubalgebra H b').lie_mem hx hy)
  · rw [killingCartanProjection_eq_zero_of_mem_positiveNilradical b' (hlie hx hy)]
    exact (trivial_lie_zero H H _ _).symm
  · rw [borelSubalgebra_toSubmodule] at hx
    obtain ⟨x, hxH, m, hm, rfl⟩ := Submodule.mem_sup.1 hx
    lift x to H using hxH
    have hproj : killingCartanProjection H (x + m) = x := by
      simp [killingCartanProjection_eq_zero_of_mem_positiveNilradical b' hm]
    rw [hproj]
    simp [hκ.apply_killingCartanProjection,
      hκ.apply_eq_zero_of_mem_positiveNilradical_of_mem_borelSubalgebra b' hm hy]

/-- **The Miura homomorphism in terms of invariant functions**: for a function `g` on the level set
which is invariant under `𝔫((t))`, it sends the restriction of `g` to the slice `f + ker (ad e)` to
the restriction of `g` to `f + H`. -/
theorem miuraHom_restrictSlice {g : LaurentCoordinateAlgebra ι K}
    (hg : g ∈ (affinePoisson c hκ hκs).normalizer
      (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f))) :
    miuraHom c a hκb t p (restrictSlice c κ f (fun j ↦ (p j : 𝔤)) g) =
      hamiltonianMap c a (killingCartanProjection H) (κ f) g := by
  rw [miuraHom_apply]
  exact (RingHom.sub_mem_ker_iff _).1 <| levelIdeal_le_ker_hamiltonianMap c a f
    (fun x hx ↦ killingCartanProjection_eq_zero_of_mem_positiveNilradical b hx)
    (extendSlice_restrictSlice_sub_mem_levelIdeal c hκ hκs hκb t p hg)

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
  simpa [miuraHom_apply] using
    (isPoissonHom_hamiltonianMap_killingCartanProjection_comp_val_normalizer c a hκ hκs
      (by simp [t.lie_lie_smul_f K])).map_apply ⟨_, h₁⟩ ⟨_, h₂⟩

end Poisson

end TauCeti.CurrentAlgebra
