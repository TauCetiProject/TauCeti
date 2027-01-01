/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import TauCeti.LinearAlgebra.Alternating.Derivation
public import TauCeti.LinearAlgebra.Alternating.PairedWedge
import TauCeti.LinearAlgebra.Alternating.Basic
import TauCeti.LinearAlgebra.Alternating.Curry

/-!
# The Lie module of alternating maps

Let `M` and `N` be modules over a Lie algebra `L`. Then `L` acts on the alternating maps
`ω : M [⋀^ι]→ₗ[R] N` by
`⁅x, ω⁆ v = ⁅x, ω v⁆ - ∑ i, ω (update v i ⁅x, v i⁆)`,
extending Mathlib's action `LinearMap.instLieRingModule` on linear maps. The first term is the
action on the values and the second is the derivation induced by the action on the arguments
(`LinearMap.alternatingDerivation`). For `M = L` acting on itself by the adjoint action, these are
the cochains of the Chevalley–Eilenberg complex of `L` with coefficients in `N`, and `⁅x, ω⁆` is
the Lie derivative of `ω` along `x`.

Inserting a first argument intertwines the action up to the action on that argument
(`AlternatingMap.curryLeft_lie`); this is the identity `[L_x, ι_y] = ι_{[x, y]}` between Lie
derivatives and interior products.

If a second Lie algebra `L'` acts on `M`, `N` and `L` through derivations of the action of `L`
(`IsLieTower L' L M` and `IsLieTower L' L N`), then it also acts on alternating maps through
derivations of the action of `L` (`AlternatingMap.instIsLieTower`). For an ideal `L` of `L'`,
this is how `L'` acts on the Chevalley–Eilenberg cochains of `L`.

The action commutes with reindexing the arguments (`AlternatingMap.lie_domDomCongr`), and for a
pairing `μ` of coefficient modules on which `L` acts by derivations, it is a derivation of the
paired wedge (`AlternatingMap.lie_pairedWedge`):
`⁅x, φ ∧ ψ⁆ = ⁅x, φ⁆ ∧ ψ + φ ∧ ⁅x, ψ⁆`. This is the Lie derivative half of the Leibniz rule for
the cup product of Chevalley–Eilenberg cochains.

The action is natural: maps of arguments and values intertwining the action of `y` with that of
`x` intertwine `⁅y, -⁆` with `⁅x, -⁆` on alternating maps
(`AlternatingMap.compLinearMap_lie_eq_compAlternatingMap_lie`).

## References

* C. Chevalley and S. Eilenberg, *Cohomology theory of Lie groups and Lie algebras*,
  Trans. Amer. Math. Soc. 63 (1948), 85–124.
-/

public section

open Function

namespace AlternatingMap

variable {R L M N ι : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
  [Fintype ι] [DecidableEq ι]

/-- A Lie algebra acting on `M` and `N` acts on alternating maps from `M` to `N`, on the values
and, as a derivation, on the arguments. -/
instance instBracket : Bracket L (M [⋀^ι]→ₗ[R] N) where
  bracket x ω := LinearMap.compAlternatingMapₗ R (LieModule.toEnd R L N x) ω -
    (LieModule.toEnd R L M x).alternatingDerivation ω

/-- The action splits into the action on values and the derivation on arguments. -/
theorem lie_def (x : L) (ω : M [⋀^ι]→ₗ[R] N) :
    ⁅x, ω⁆ = LinearMap.compAlternatingMapₗ R (LieModule.toEnd R L N x) ω -
      (LieModule.toEnd R L M x).alternatingDerivation ω :=
  (rfl)

/-- The value of `⁅x, ω⁆`: the action on the value of `ω`, minus the values of `ω` with `x`
acting on one argument at a time. -/
@[simp]
theorem lie_apply (x : L) (ω : M [⋀^ι]→ₗ[R] N) (v : ι → M) :
    ⁅x, ω⁆ v = ⁅x, ω v⁆ - ∑ i, ω (update v i ⁅x, v i⁆) := by
  simp [lie_def, LinearMap.alternatingDerivation_apply]

/-- The action on alternating maps is a Lie ring module: the actions on values commute with the
derivations, and both are representations. -/
instance instLieRingModule : LieRingModule L (M [⋀^ι]→ₗ[R] N) where
  add_lie x y ω := by
    simp only [lie_def, map_add, LinearMap.compAlternatingMapₗ_apply,
      LinearMap.add_compAlternatingMap, LinearMap.add_apply, LinearMap.alternatingDerivation_add]
    abel
  lie_add x ω ω' := by
    simp only [lie_def, map_add]
    abel
  leibniz_lie x y ω := by
    set X := LieModule.toEnd R L M x
    set Y := LieModule.toEnd R L M y
    set ρ := fun a : L ↦ LinearMap.compAlternatingMapₗ (ι := ι) (M := M) R (LieModule.toEnd R L N a)
    -- The actions on values commute with the derivations, so only the commutators of the actions
    -- on values and of the derivations remain.
    have hcomm (a : L) (f : M →ₗ[R] M) (ω : M [⋀^ι]→ₗ[R] N) :
        ρ a (f.alternatingDerivation ω) = f.alternatingDerivation (ρ a ω) :=
      (f.alternatingDerivation_compAlternatingMap _ ω).symm
    have hval : ρ ⁅x, y⁆ ω = ρ x (ρ y ω) - ρ y (ρ x ω) := by
      ext v
      simp [ρ]
    have hXY : LieModule.toEnd R L M ⁅x, y⁆ = X ∘ₗ Y - Y ∘ₗ X := by
      ext m
      simp [X, Y]
    have hder := X.alternatingDerivation_alternatingDerivation_sub Y ω
    rw [sub_eq_iff_eq_add] at hder
    simp only [lie_def, map_sub, LinearMap.sub_apply, hXY, LinearMap.alternatingDerivation_sub]
    rw [hval, hcomm, hcomm, hder]
    abel

/-- The action on alternating maps is `R`-bilinear. -/
instance instLieModule : LieModule R L (M [⋀^ι]→ₗ[R] N) where
  smul_lie t x ω := by
    ext v
    simp [Finset.smul_sum, smul_sub]
  lie_smul t x ω := by
    ext v
    simp [Finset.smul_sum, smul_sub]

/-- If a second Lie algebra `L'` acts on `L`, `M` and `N` so that `L'` acts on `M` and on `N`
through derivations of the action of `L` (`IsLieTower L' L M`, `IsLieTower L' L N`), then it acts on
alternating maps from `M` to `N` through derivations of the action of `L`. For an ideal `L` of a Lie
algebra `L'`, this is the action of `L'` on the Chevalley–Eilenberg cochains of `L`. -/
instance instIsLieTower {L' : Type*} [LieRing L'] [LieAlgebra R L'] [Bracket L' L]
    [LieRingModule L' M] [LieModule R L' M] [LieRingModule L' N] [LieModule R L' N]
    [IsLieTower L' L M] [IsLieTower L' L N] : IsLieTower L' L (M [⋀^ι]→ₗ[R] N) where
  leibniz_lie x y ω := by
    -- As for `instLieRingModule`, the actions on values commute with the derivations, so only the
    -- commutators of the actions on values and of the derivations remain.
    have hcomm (g : N →ₗ[R] N) (f : M →ₗ[R] M) (ω : M [⋀^ι]→ₗ[R] N) :
        LinearMap.compAlternatingMapₗ R g (f.alternatingDerivation ω) =
          f.alternatingDerivation (LinearMap.compAlternatingMapₗ R g ω) :=
      (f.alternatingDerivation_compAlternatingMap _ ω).symm
    have hval : LinearMap.compAlternatingMapₗ R (LieModule.toEnd R L' N x)
        (LinearMap.compAlternatingMapₗ R (LieModule.toEnd R L N y) ω) =
          LinearMap.compAlternatingMapₗ R (LieModule.toEnd R L N ⁅x, y⁆) ω +
            LinearMap.compAlternatingMapₗ R (LieModule.toEnd R L N y)
              (LinearMap.compAlternatingMapₗ R (LieModule.toEnd R L' N x) ω) := by
      ext v
      simp [leibniz_lie x y]
    have hXY : LieModule.toEnd R L M ⁅x, y⁆ =
        LieModule.toEnd R L' M x ∘ₗ LieModule.toEnd R L M y -
          LieModule.toEnd R L M y ∘ₗ LieModule.toEnd R L' M x := by
      ext m
      simp [leibniz_lie x y m]
    have hder := (LieModule.toEnd R L' M x).alternatingDerivation_alternatingDerivation_sub
      (LieModule.toEnd R L M y) ω
    rw [sub_eq_iff_eq_add] at hder
    simp only [lie_def, map_sub, hXY, LinearMap.alternatingDerivation_sub, LinearMap.sub_apply,
      hcomm, hval, hder]
    abel

/-- Inserting `y` as the first argument of `⁅x, ω⁆` is the action of `x` on `ω.curryLeft y`,
corrected by inserting `⁅x, y⁆` instead. -/
theorem curryLeft_lie {n : ℕ} (x : L) (ω : M [⋀^Fin (n + 1)]→ₗ[R] N) (y : M) :
    ⁅x, ω⁆.curryLeft y = ⁅x, ω.curryLeft y⁆ - ω.curryLeft ⁅x, y⁆ := by
  ext v
  simp [Fin.sum_univ_succ, Matrix.vecCons, ← Fin.cons_update, Fin.update_cons_zero]
  abel

/-- Naturality of the action: if `g : M' → M` and `f : N' → N` intertwine the action of `y` with
that of `x`, then `ω ∘ g = f ∘ ω'` implies `⁅x, ω⁆ ∘ g = f ∘ ⁅y, ω'⁆`. -/
theorem compLinearMap_lie_eq_compAlternatingMap_lie {L' M' N' : Type*} [LieRing L']
    [LieAlgebra R L']
    [AddCommGroup M'] [Module R M'] [LieRingModule L' M'] [LieModule R L' M']
    [AddCommGroup N'] [Module R N'] [LieRingModule L' N'] [LieModule R L' N']
    {g : M' →ₗ[R] M} {f : N' →ₗ[R] N} {x : L} {y : L'} (hg : ∀ m, g ⁅y, m⁆ = ⁅x, g m⁆)
    (hf : ∀ n, f ⁅y, n⁆ = ⁅x, f n⁆) {ω : M [⋀^ι]→ₗ[R] N} {ω' : M' [⋀^ι]→ₗ[R] N'}
    (h : ω.compLinearMap g = f.compAlternatingMap ω') :
    ⁅x, ω⁆.compLinearMap g = f.compAlternatingMap ⁅y, ω'⁆ := by
  have h' (w : ι → M') : ω (fun i ↦ g (w i)) = f (ω' w) := by simpa using congr($h w)
  ext v
  simp [← h', hf, apply_update (fun _ ↦ ⇑g), hg]

/-- Composing with a map `f` of values that commutes with the action of `x` commutes with the action
of `x` on alternating maps. Only this one element `x` has to commute with `f`. -/
theorem lie_compAlternatingMap {N' : Type*} [AddCommGroup N'] [Module R N'] [LieRingModule L N']
    [LieModule R L N'] {f : N →ₗ[R] N'} {x : L} (hf : ∀ n, f ⁅x, n⁆ = ⁅x, f n⁆)
    (ω : M [⋀^ι]→ₗ[R] N) : ⁅x, f.compAlternatingMap ω⁆ = f.compAlternatingMap ⁅x, ω⁆ := by
  ext v
  simp [hf]

/-- The action commutes with reindexing the arguments. -/
@[simp]
theorem lie_domDomCongr {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (x : L)
    (ω : M [⋀^ι]→ₗ[R] N) (e : ι ≃ ι') :
    ⁅x, ω.domDomCongr e⁆ = ⁅x, ω⁆.domDomCongr e := by
  ext v
  simp only [lie_apply, domDomCongr_apply]
  congr 1
  refine (Fintype.sum_equiv e _ _ fun i ↦ ?_).symm
  simp only [Function.comp_def]
  congr 1
  ext j
  by_cases h : j = i <;> simp [h]

/-- For a pairing `μ` on which `x` acts as a derivation, the action of `x` is a derivation of the
paired wedge: `⁅x, φ ∧ ψ⁆ = ⁅x, φ⁆ ∧ ψ + φ ∧ ⁅x, ψ⁆`. -/
theorem lie_pairedWedge {N₁ N₂ : Type*} [AddCommGroup N₁] [Module R N₁] [LieRingModule L N₁]
    [LieModule R L N₁] [AddCommGroup N₂] [Module R N₂] [LieRingModule L N₂] [LieModule R L N₂]
    (μ : N₁ →ₗ[R] N₂ →ₗ[R] N) (x : L) (hμ : ∀ m n, ⁅x, μ m n⁆ = μ ⁅x, m⁆ n + μ m ⁅x, n⁆)
    {k l : ℕ} (φ : M [⋀^Fin k]→ₗ[R] N₁) (ψ : M [⋀^Fin l]→ₗ[R] N₂) :
    ⁅x, pairedWedge μ φ ψ⁆ = pairedWedge μ ⁅x, φ⁆ ψ + pairedWedge μ φ ⁅x, ψ⁆ := by
  -- Induction on the degrees through the interior products, which are antiderivations of the
  -- paired wedge and commute with the action up to the action on the inserted argument.
  induction k generalizing l with
  | zero =>
    simp only [pairedWedge_fin_zero_left, lie_domDomCongr, ← domDomCongr_add]
    congr 1
    ext v
    simp only [lie_apply, LinearMap.compAlternatingMap_apply, hμ, Finset.univ_eq_empty,
      Matrix.empty_eq, Finset.sum_const, Finset.card_empty, zero_nsmul, sub_zero, add_apply,
      map_sub, map_sum]
    abel
  | succ k ih =>
    induction l with
    | zero =>
      simp only [pairedWedge_fin_zero_right]
      ext v
      simp only [Nat.add_zero, lie_apply, LinearMap.compAlternatingMap_apply, LinearMap.flip_apply,
        hμ, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, add_apply, map_sub, map_sum]
      abel
    | succ l ihl =>
      refine curryLeft_injective (LinearMap.ext fun y ↦ ?_)
      simp only [curryLeft_lie, curryLeft_pairedWedge, curryLeft_add, lie_add, lie_zsmul,
        lie_domDomCongr, ih, ihl, map_sub, LinearMap.sub_apply, LinearMap.add_apply,
        domDomCongr_add, domDomCongr_sub, smul_add, smul_sub]
      abel

end AlternatingMap
