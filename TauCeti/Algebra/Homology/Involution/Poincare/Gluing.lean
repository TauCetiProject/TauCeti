/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Involution.Poincare.Pair
import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.Algebra.Homology.AddCommGrpCat.HomotopyCofiber
import TauCeti.Algebra.Homology.HomotopyCategory.DegreewiseSplit
import TauCeti.Algebra.Homology.HomotopyCofiber.DegreewiseSplit
import TauCeti.Algebra.Homology.ModuleCat.Biprod
import TauCeti.Algebra.Homology.ModuleCat.HomotopyCofiber
import TauCeti.Algebra.Homology.ShortComplex.Splitting

/-!
# Gluing symmetric Poincaré pairs

Let `J` be a module with involution on `M` over a ring `R`, let `X` and `B` be `n`-dimensional
symmetric Poincaré complexes with coefficients in `J`, and suppose that `X ⊕ B ⊕ (-B)` is the
boundary of a symmetric Poincaré pair. The two copies of `B` have opposite symmetric structures, so
the pair can be glued to itself along them, and `X` is the boundary of the result. This file proves
that `X` is a boundary, for a pair whose boundary is related to `X ⊕ B ⊕ (-B)` by any
quasi-isomorphism preserving the symmetric structures
(`SymmetricPoincarePair.exists_boundary_eq_of_orthogonalSum_orthogonalSum_neg_self`).

The usual gluing of two cobordisms along a common boundary component is the case in which the pair
is an orthogonal sum: if `X ⊕ (-B)` and `B ⊕ (-Y)` are the boundaries of `P` and `Q`, then the
boundary of `P ⊕ Q` is `(X ⊕ (-Y)) ⊕ (B ⊕ (-B))` up to the order of the summands, so that
`X ⊕ (-Y)` is a boundary. The theorem also shows that a Poincaré complex whose class in the L-group
vanishes is a boundary
(`TauCeti.ModuleWithInvolution.ShortSymmetricLGroup.mk_eq_zero_iff_exists_boundary_eq`).

## The construction

Write `f : X ⊞ (B ⊞ B) ⟶ W` for the chain map of the pair. Adding a contractible complex to `W`, we
may assume that the restriction of `f` to the antidiagonal `B ⟶ X ⊞ (B ⊞ B)`, `b ↦ (0, b, -b)`, is
split injective in every degree. The target of the glued pair is the quotient `E` of `W` by the
image of `B`. As the quotient of `X ⊞ (B ⊞ B)` by the antidiagonal is `X ⊞ B`, the map `f` induces a
chain map `h : X ⊞ B ⟶ E`, and the glued pair is the restriction of `h` to `X`.

A relative symmetric structure on `f` consists of a cycle `φ` on the boundary and an element `ψ`
which bounds its image in `W`. The image of `φ` on `X ⊞ B` is concentrated on `X`, since the
contributions of `B` and `-B` cancel, and the image of `ψ` on `E` bounds its image there. This gives
the relative symmetric structure on `X ⟶ E`.

The relative Poincaré condition is a comparison of two sequences of duals. The mapping cones of the
duals of `f`, of `h` and of `X ⟶ E` are related by a homotopy equivalence `cone (Dh) ≃ cone (Df)`
and the degreewise split sequence `DB ⟶ cone (Dh) ⟶ cone (DE ⟶ DX)`, and there is the degreewise
split sequence `DE ⟶ DW ⟶ DB`. The structure on `f` pairs `cone (Df)` with `DW`, that of `B` pairs
`DB` with itself, and the glued structure pairs `cone (DE ⟶ DX)` with `DE`. As the first two
pairings are nonsingular, so is the third, by
`TauCeti.ModuleWithInvolution.isNonsingularPairing_of_splitting`.

## References

* A. Ranicki, *The algebraic theory of surgery I. Foundations*, Proc. London Math. Soc. (3) 40
  (1980), 87–192, §3, pp. 133–139.
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Definition 1.2.19 and Remarks 1.2.20–1.2.21.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex ComplexShape

universe u v

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {J : ModuleWithInvolution R M} {m n : ℤ}

/-! ### The glued relative structure

In this section everything is expressed through the dual complexes: `g : K' ⟶ K` stands for the dual
of the chain map of the given pair, and `g'' ≫ v : E ⟶ N ⟶ Q` for the dual of that of the glued
pair. -/

section Glue

variable {E K' K N P Q : ChainComplex (ModuleCat.{v} R) ℤ}

/-- The element `w` pairing the mapping cone of `g` with `K'` has the values
`(x, y) ↦ φ₀(x₂, g y) - (-1)ⁿ ψ₀(x₁, y)` of the duality class of the relative symmetric structure
`(φ, ψ)`, for `x = (x₁, x₂)`. -/
private def HasDualityValues (g : K' ⟶ K) (hmn : (down ℤ).Rel m n)
    (φ : (J.symmetricPairingComplex K).X n) (ψ : (J.symmetricPairingComplex K').X m)
    (w : (J.pairingComplex (homotopyCofiber g) K').X n) : Prop :=
  ∀ (a b c : ℤ) (h : a + b + n = 0) (hc : (down ℤ).Rel a c) (x : (homotopyCofiber g).X a)
    (y : K'.X b), w a b ⟨h⟩ x y =
      (((J.pairingComplex K K).homotopyFixedPointsπ (J.pairingTranspose K K)
          (J.pairingTranspose_comp_pairingTranspose K K)).f n).hom φ a b ⟨h⟩
            ((homotopyCofiber.sndX g a).hom x) ((g.f b).hom y) -
        n.negOnePow • (((J.pairingComplex K' K').homotopyFixedPointsπ (J.pairingTranspose K' K')
          (J.pairingTranspose_comp_pairingTranspose K' K')).f m).hom ψ c b
            ⟨by have : c + 1 = a := hc; have : n + 1 = m := hmn; omega⟩
              ((homotopyCofiber.fstX g a c hc).hom x) y

variable {g : K' ⟶ K} {g'' : E ⟶ N} {k : E ⟶ K'} {p : K' ⟶ P} {q : N ⟶ K} {u : K ⟶ P} {s : P ⟶ N}
  {v : N ⟶ Q} {hmn : (down ℤ).Rel m n} {φ : (J.symmetricPairingComplex K).X n}
  {ψ : (J.symmetricPairingComplex K').X m} {w : (J.pairingComplex (homotopyCofiber g) K').X n}

/-- The duality pairing of `(φ, ψ)`, pulled back to `P` through the mapping cone of `g''`, is the
pairing `φP` of `P` with itself, if the pairing underlying `φ` restricts to `φP`. -/
private lemma HasDualityValues.pairingComplexMap_inr_eq (hw : HasDualityValues g hmn φ ψ w)
    (hu : g ≫ u = p) (hg : g'' ≫ q = k ≫ g) {φP : (J.pairingComplex P P).X n}
    (hP : ((J.pairingComplexMap (s ≫ q) (𝟙 K)).f n).hom
        ((((J.pairingComplex K K).homotopyFixedPointsπ (J.pairingTranspose K K)
          (J.pairingTranspose_comp_pairingTranspose K K)).f n).hom φ) =
      ((J.pairingComplexMap (𝟙 P) u).f n).hom φP) :
    ((J.pairingComplexMap (s ≫ homotopyCofiber.inr g'') (𝟙 K')).f n).hom
        (((J.pairingComplexMap (homotopyCofiber.mapArrowHom g'' g (fun j ↦ ⟨j + 1, rfl⟩)
          (Arrow.homMk k q hg.symm)) (𝟙 K')).f n).hom w) =
      ((J.pairingComplexMap (𝟙 P) p).f n).hom φP := by
  refine pairingComplex_X_ext fun a b h (x : P.X a) y ↦ ?_
  let μ := homotopyCofiber.mapArrowHom g'' g (fun j ↦ ⟨j + 1, rfl⟩) (Arrow.homMk k q hg.symm)
  have ha : (down ℤ).Rel a (a - 1) := by simp
  have hP' := congr($hP a b ⟨h⟩ x ((g.f b).hom y))
  have hu' := congr((($hu).f b).hom y)
  -- The coordinates in the mapping cone of `g` of the image of an element of `P`.
  have h₁ := congr(($(show s.f a ≫ (homotopyCofiber.inr g'').f a ≫ μ.f a ≫
    homotopyCofiber.sndX g a = s.f a ≫ q.f a by simp [μ])).hom x)
  have h₂ := congr(($(show s.f a ≫ (homotopyCofiber.inr g'').f a ≫ μ.f a ≫
    homotopyCofiber.fstX g a (a - 1) ha = 0 by simp [μ])).hom x)
  simp only [μ, pairingComplexMap_f_apply, comp_f, id_f, ModuleCat.hom_comp, ModuleCat.hom_id,
    LinearMap.comp_apply, LinearMap.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
    at hP' hu' h₁ h₂
  simp only [pairingComplexMap_f_apply, hw a b (a - 1) h ha, comp_f, id_f, ModuleCat.hom_comp,
    ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply]
  rw [h₁, h₂, hP', hu', map_zero, _root_.zero_apply, smul_zero, sub_zero]

/-- The duality pairings of `(φ, ψ)` and of the glued structure `(φQ, k^* ψ)` agree on the mapping
cone of `g''` and `E`, if `φ` and `φQ` agree on `N`. -/
private lemma HasDualityValues.pairingComplexMap_eq (hw : HasDualityValues g hmn φ ψ w)
    (hg : g'' ≫ q = k ≫ g) {φQ : (J.symmetricPairingComplex Q).X n}
    {w' : (J.pairingComplex (homotopyCofiber (g'' ≫ v)) E).X n}
    (hw' : HasDualityValues (g'' ≫ v) hmn φQ (((J.symmetricPairingComplexMap k).f m).hom ψ) w')
    (hQ : ((J.symmetricPairingComplexMap q).f n).hom φ =
      ((J.symmetricPairingComplexMap v).f n).hom φQ) :
    ((J.pairingComplexMap (𝟙 _) k).f n).hom
        (((J.pairingComplexMap (homotopyCofiber.mapArrowHom g'' g (fun j ↦ ⟨j + 1, rfl⟩)
          (Arrow.homMk k q hg.symm)) (𝟙 K')).f n).hom w) =
      ((J.pairingComplexMap (homotopyCofiber.mapArrowHom g'' (g'' ≫ v) (fun j ↦ ⟨j + 1, rfl⟩)
        (Arrow.homMk (𝟙 E) v)) (𝟙 E)).f n).hom w' := by
  refine pairingComplex_X_ext fun a b h x y ↦ ?_
  have ha : (down ℤ).Rel a (a - 1) := by simp
  have hc : ∀ j, ∃ i, (down ℤ).Rel i j := fun j ↦ ⟨j + 1, rfl⟩
  have h₁ := congr(($(homotopyCofiber.mapArrowHom_f_sndX g'' g hc
    (Arrow.homMk k q hg.symm) a)).hom x)
  have h₂ := congr(($(homotopyCofiber.mapArrowHom_f_fstX g'' g hc
    (Arrow.homMk k q hg.symm) a (a - 1) ha)).hom x)
  have h₃ := congr(($(homotopyCofiber.mapArrowHom_f_sndX g'' (g'' ≫ v) hc
    (Arrow.homMk (𝟙 E) v) a)).hom x)
  have h₄ := congr(($(homotopyCofiber.mapArrowHom_f_fstX g'' (g'' ≫ v) hc
    (Arrow.homMk (𝟙 E) v) a (a - 1) ha)).hom x)
  have h₅ := congr((($hg).f b).hom y)
  have hQ' := congr((((J.pairingComplex N N).homotopyFixedPointsπ (J.pairingTranspose N N)
    (J.pairingTranspose_comp_pairingTranspose N N)).f n).hom $hQ a b ⟨h⟩
      ((homotopyCofiber.sndX g'' a).hom x) ((g''.f b).hom y))
  simp only [homotopyFixedPointsπ_f_symmetricPairingComplexMap_f_apply, comp_f, id_f,
    ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply,
    Arrow.homMk_left, Arrow.homMk_right] at h₁ h₂ h₃ h₄ h₅ hQ'
  simp only [pairingComplexMap_f_apply, hw a b (a - 1) h ha, hw' a b (a - 1) h ha, id_f, comp_f,
    homotopyFixedPointsπ_f_symmetricPairingComplexMap_f_apply,
    ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply]
  rw [h₁, h₂, h₃, h₄, ← h₅, hQ']

/-- **The glued relative structure.** Let `(φ, ψ)` be a relative symmetric cycle on `g`, and suppose
that the pullback of `φ` along `q` is the pullback along `v` of a cycle `φQ`. Then `(φQ, k^* ψ)` is
a relative symmetric cycle on `g'' ≫ v`. -/
private lemma exists_cycles_comp (hg : g'' ≫ q = k ≫ g) (hmn : (down ℤ).Rel m n)
    (z : (J.relativeSymmetricPairingComplex g).cycles m)
    (φQ : (J.symmetricPairingComplex Q).cycles n)
    (hQ : ((J.symmetricPairingComplexMap q).f n).hom
        ((homotopyCofiber.fstX (J.symmetricPairingComplexMap g) m n hmn).hom
          (((J.relativeSymmetricPairingComplex g).iCycles m).hom z)) =
      ((J.symmetricPairingComplexMap v).f n).hom
        (((J.symmetricPairingComplex Q).iCycles n).hom φQ)) :
    ∃ z' : (J.relativeSymmetricPairingComplex (g'' ≫ v)).cycles m,
      (homotopyCofiber.fstX (J.symmetricPairingComplexMap (g'' ≫ v)) m n hmn).hom
          (((J.relativeSymmetricPairingComplex (g'' ≫ v)).iCycles m).hom z') =
        ((J.symmetricPairingComplex Q).iCycles n).hom φQ ∧
      (homotopyCofiber.sndX (J.symmetricPairingComplexMap (g'' ≫ v)) m).hom
          (((J.relativeSymmetricPairingComplex (g'' ≫ v)).iCycles m).hom z') =
        ((J.symmetricPairingComplexMap k).f m).hom
          ((homotopyCofiber.sndX (J.symmetricPairingComplexMap g) m).hom
            (((J.relativeSymmetricPairingComplex g).iCycles m).hom z)) := by
  let t := ((J.relativeSymmetricPairingComplex g).iCycles m).hom z
  let φ := (homotopyCofiber.fstX (J.symmetricPairingComplexMap g) m n hmn).hom t
  let ψ := (homotopyCofiber.sndX (J.symmetricPairingComplexMap g) m).hom t
  have hd : ((J.symmetricPairingComplexMap g).f n).hom φ +
      ((J.symmetricPairingComplex K').d m n).hom ψ = 0 :=
    (homotopyCofiber.addCommGrpCat_d_sndX_apply (J.symmetricPairingComplexMap g) hmn t).symm.trans
      ((congrArg _ (addCommGrpCat_d_iCycles_apply _ _ _ _)).trans (map_zero _))
  refine homotopyCofiber.addCommGrpCat_exists_cycles_of_add_eq_zero
    (J.symmetricPairingComplexMap (g'' ≫ v)) hmn φQ _ ?_
  have e : J.symmetricPairingComplexMap q ≫ J.symmetricPairingComplexMap g'' =
      J.symmetricPairingComplexMap g ≫ J.symmetricPairingComplexMap k := by
    rw [← symmetricPairingComplexMap_comp, ← symmetricPairingComplexMap_comp, hg]
  have e₁ := congr((($e).f n).hom φ)
  have e₂ := congr(($((J.symmetricPairingComplexMap k).comm m n)).hom ψ)
  simp only [comp_f, AddCommGrpCat.comp_apply] at e₁ e₂
  rw [symmetricPairingComplexMap_comp, comp_f, AddCommGrpCat.comp_apply, ← hQ, e₁, e₂, ← map_add,
    hd, map_zero]

/-- **Gluing, in terms of the dual complexes.** Let

* `E ⟶ K' ⟶ P`, `N ⟶ K ⟶ P` and `P ⟶ N ⟶ Q` be degreewise split sequences,
* `g : K' ⟶ K` and `g'' : E ⟶ N` give a map from the first to the second which is the identity on
  `P`,
* the class of `z = (φ, ψ)` be a relative symmetric structure on `g` which satisfies the relative
  Poincaré condition.

Suppose that `φ` restricts on `N` to the pullback of a cycle `φQ` on `Q`, and that its underlying
pairing of `P` with `K` is the pullback of a nonsingular pairing `φP` of `P` with itself. Then there
is a relative symmetric structure on `E ⟶ N ⟶ Q` with boundary `φQ` which satisfies the relative
Poincaré condition. -/
private theorem exists_isRelativePoincare_of_splitting {wk : k ≫ p = 0} {wq : q ≫ u = 0}
    {ws : s ≫ v = 0} (σ : ∀ i, ((ShortComplex.mk k p wk).map (eval _ _ i)).Splitting)
    (τ : ∀ i, ((ShortComplex.mk q u wq).map (eval _ _ i)).Splitting)
    (ρ : ∀ i, ((ShortComplex.mk s v ws).map (eval _ _ i)).Splitting)
    (hu : g ≫ u = p) (hg : g'' ≫ q = k ≫ g) (hmn : (down ℤ).Rel m n)
    (z : (J.relativeSymmetricPairingComplex g).cycles m)
    (φQ : (J.symmetricPairingComplex Q).cycles n) (φP : (J.pairingComplex P P).cycles n)
    (hQ : ((J.symmetricPairingComplexMap q).f n).hom
        ((homotopyCofiber.fstX (J.symmetricPairingComplexMap g) m n hmn).hom
          (((J.relativeSymmetricPairingComplex g).iCycles m).hom z)) =
      ((J.symmetricPairingComplexMap v).f n).hom (((J.symmetricPairingComplex Q).iCycles n).hom φQ))
    (hP : ((J.pairingComplexMap (s ≫ q) (𝟙 K)).f n).hom
        ((((J.pairingComplex K K).homotopyFixedPointsπ (J.pairingTranspose K K)
          (J.pairingTranspose_comp_pairingTranspose K K)).f n).hom
            ((homotopyCofiber.fstX (J.symmetricPairingComplexMap g) m n hmn).hom
              (((J.relativeSymmetricPairingComplex g).iCycles m).hom z))) =
      ((J.pairingComplexMap (𝟙 P) u).f n).hom (((J.pairingComplex P P).iCycles n).hom φP))
    (hz : IsRelativePoincare g hmn (((J.relativeSymmetricPairingComplex g).homologyπ m).hom z))
    (hφP : IsNonsingularPairing (((J.pairingComplex P P).homologyπ n).hom φP)) :
    ∃ η : (J.relativeSymmetricPairingComplex (g'' ≫ v)).homology m,
      (homotopyCofiber.homologyδ (J.symmetricPairingComplexMap (g'' ≫ v)) (fun j ↦ ⟨j + 1, rfl⟩)
        m n hmn).hom η = ((J.symmetricPairingComplex Q).homologyπ n).hom φQ ∧
      IsRelativePoincare (g'' ≫ v) hmn η := by
  obtain ⟨z', hf, hs⟩ := exists_cycles_comp hg hmn z φQ hQ
  refine ⟨((J.relativeSymmetricPairingComplex (g'' ≫ v)).homologyπ m).hom z',
    homotopyCofiber.addCommGrpCat_homologyδ_homologyπ_eq _ _ hmn z' φQ hf, ?_⟩
  obtain ⟨w, hw, hw₀⟩ := J.exists_relativeDualityClass_homologyπ_eq g hmn z
  obtain ⟨w', hw', hw'₀⟩ := J.exists_relativeDualityClass_homologyπ_eq (g'' ≫ v) hmn z'
  rw [hf, hs] at hw'₀
  rw [isRelativePoincare_iff, hw] at hz
  rw [isRelativePoincare_iff, hw']
  have hc : ∀ j, ∃ i, (down ℤ).Rel i j := fun j ↦ ⟨j + 1, rfl⟩
  -- The mapping cone of `g''` is homotopy equivalent to that of `g`, since the sequence of mapping
  -- cones of the map `(g'', g, 𝟙 P)` is degreewise split and the cone of `𝟙 P` is contractible.
  let Φ : ShortComplex.mk k p wk ⟶ ShortComplex.mk q u wq :=
    { τ₁ := g'', τ₂ := g, τ₃ := 𝟙 P, comm₁₂ := hg, comm₂₃ := by simp [hu] }
  obtain ⟨(μ : HomotopyEquiv (homotopyCofiber g'') (homotopyCofiber g)),
    (hμ : μ.hom = homotopyCofiber.mapArrowHom g'' g hc (Arrow.homMk k q hg.symm))⟩ :=
    (ChainComplex.homotopyEquivalences_shortComplexF_iff_of_splitting
      fun i ↦ homotopyCofiber.mapShortComplexSplitting hc Φ (by simp) (σ _) (τ i)).2
      ⟨homotopyCofiber.homotopyToZeroOfId P hc⟩
  -- Compare `P ⟶ cone g'' ⟶ cone (g'' ≫ v)` with `E ⟶ K' ⟶ P`.
  refine isNonsingularPairing_of_splitting (J := J)
    (fun i ↦ homotopyCofiber.compShortComplexSplitting hc g'' (by simp) (ρ i)) σ φP
    ((cyclesMap (J.pairingComplexMap μ.hom (𝟙 K')) n).hom w) w' ?_ ?_ hφP ?_
  · apply addCommGrpCat_iCycles_injective
    simp only [addCommGrpCat_iCycles_cyclesMap_apply, hμ]
    exact (HasDualityValues.pairingComplexMap_inr_eq (hmn := hmn) hw₀ hu hg hP).symm
  · apply addCommGrpCat_iCycles_injective
    simp only [addCommGrpCat_iCycles_cyclesMap_apply, hμ]
    exact HasDualityValues.pairingComplexMap_eq (hmn := hmn) hw₀ hg hw'₀ hQ
  · have := (isNonsingularPairing_homologyMap_iff μ (.refl K') _).2 hz
    rwa [HomotopyEquiv.refl_hom, addCommGrpCat_homologyMap_homologyπ_apply] at this

end Glue

namespace SymmetricPoincarePair

/-! ### The antidiagonal and the fold map -/

/-- The antidiagonal `b ↦ (0, b, -b)`. -/
private def antidiag (X B : ChainComplex (ModuleCat.{v} R) ℤ) : B ⟶ X ⊞ (B ⊞ B) :=
  (biprod.inl - biprod.inr) ≫ biprod.inr

/-- The fold map `(x, b, b') ↦ (x, b + b')`. -/
private def foldMap (X B : ChainComplex (ModuleCat.{v} R) ℤ) : X ⊞ (B ⊞ B) ⟶ X ⊞ B :=
  biprod.map (𝟙 X) (biprod.desc (𝟙 B) (𝟙 B))

private lemma antidiag_foldMap (X B : ChainComplex (ModuleCat.{v} R) ℤ) :
    antidiag X B ≫ foldMap X B = 0 := by
  simp [antidiag, foldMap]

/-- The sequence of the antidiagonal and the fold map is split, by `(x, b, b') ↦ -b'` and
`(x, b) ↦ (x, b, 0)`. -/
private def antidiagSplitting (X B : ChainComplex (ModuleCat.{v} R) ℤ) :
    (ShortComplex.mk (antidiag X B) (foldMap X B) (antidiag_foldMap X B)).Splitting where
  r := -(biprod.snd ≫ biprod.snd)
  s := biprod.map (𝟙 X) biprod.inl
  f_r := by simp [antidiag]
  s_g := by
    dsimp [foldMap]
    apply biprod.hom_ext' <;> simp
  id := by
    dsimp [antidiag, foldMap]
    apply biprod.hom_ext'
    · simp
    · apply biprod.hom_ext' <;> simp [Preadditive.sub_comp]

/-- **The target of the glued pair.** If the restriction of `f : X ⊞ (B ⊞ B) ⟶ W` to the
antidiagonal is split injective in every degree, then its cokernel `π : W ⟶ E` is degreewise split,
and `f ≫ π` factors through the fold map. -/
private lemma exists_quotient_of_retraction {X B W : ChainComplex (ModuleCat.{v} R) ℤ}
    (f : X ⊞ (B ⊞ B) ⟶ W) (r : ∀ i, W.X i ⟶ B.X i)
    (hr : ∀ i, (antidiag X B ≫ f).f i ≫ r i = 𝟙 _) :
    ∃ (E : ChainComplex (ModuleCat.{v} R) ℤ) (π : W ⟶ E) (w : (antidiag X B ≫ f) ≫ π = 0)
      (_ : ∀ i, ((ShortComplex.mk _ π w).map (eval _ _ i)).Splitting) (h : X ⊞ B ⟶ E),
      foldMap X B ≫ h = f ≫ π := by
  -- `ShortComplex.cokernelSequence i` is by definition the sequence of `i` and `cokernel.π i`.
  exact ⟨_, _, cokernel.condition _, cokernelSequenceSplitting _ r hr,
    (antidiagSplitting X B).s ≫ f ≫ cokernel.π _,
    (antidiagSplitting X B).g_s_comp_eq_of_f_comp_eq_zero _
      (by rw [← Category.assoc, cokernel.condition])⟩

/-! ### The boundary structure -/

section Boundary

variable (X B : ChainComplex (ModuleCat.{v} R) ℤ) {n : ℤ}
  (φ : (J.symmetricPairingComplex (J.formDualComplex X)).X n)
  (β : (J.symmetricPairingComplex (J.formDualComplex B)).X n)

/-- The symmetric structure `φ ⊕ β ⊕ -β` on `X ⊞ (B ⊞ B)`, on the level of chains. -/
private def boundaryChain :
    (J.symmetricPairingComplex (J.formDualComplex (X ⊞ (B ⊞ B)))).X n :=
  ((J.symmetricPairingComplexMap (J.formDualComplexMap biprod.inl)).f n).hom φ +
    (((J.symmetricPairingComplexMap (J.formDualComplexMap (biprod.inl ≫ biprod.inr))).f n).hom β -
      ((J.symmetricPairingComplexMap (J.formDualComplexMap (biprod.inr ≫ biprod.inr))).f n).hom β)

/-- `foldMap` carries `φ ⊕ β ⊕ -β` to `φ`. -/
private lemma symmetricPairingComplexMap_foldMap_boundaryChain :
    ((J.symmetricPairingComplexMap (J.formDualComplexMap (foldMap X B))).f n).hom
        (boundaryChain X B φ β) =
      ((J.symmetricPairingComplexMap (J.formDualComplexMap biprod.inl)).f n).hom φ := by
  have hT {K : ChainComplex (ModuleCat.{v} R) ℤ} (ψ : K ⟶ X ⊞ (B ⊞ B))
      (φ : (J.symmetricPairingComplex (J.formDualComplex K)).X n) :
      ((J.symmetricPairingComplexMap (J.formDualComplexMap (foldMap _ _))).f n).hom
          (((J.symmetricPairingComplexMap (J.formDualComplexMap ψ)).f n).hom φ) =
        ((J.symmetricPairingComplexMap (J.formDualComplexMap (ψ ≫ foldMap _ _))).f n).hom φ := by
    rw [formDualComplexMap_comp, symmetricPairingComplexMap_comp, comp_f, AddCommGrpCat.comp_apply]
  have h₁ : biprod.inl ≫ foldMap X B = biprod.inl := by simp [foldMap]
  have h₂ : (biprod.inl ≫ biprod.inr) ≫ foldMap X B = biprod.inr := by simp [foldMap]
  have h₃ : (biprod.inr ≫ biprod.inr) ≫ foldMap X B = biprod.inr := by simp [foldMap]
  simp only [boundaryChain, map_add, map_sub, hT, h₁, h₂, h₃, sub_self, add_zero]

/-- The pairing of `φ ⊕ β ⊕ -β` with the summand `B` of `X ⊞ B` is that of `β`. -/
private lemma pairingComplexMap_foldMap_boundaryChain :
    ((J.pairingComplexMap (J.formDualComplexMap biprod.snd ≫ J.formDualComplexMap (foldMap X B))
      (𝟙 _)).f n).hom ((((J.pairingComplex _ _).homotopyFixedPointsπ (J.pairingTranspose _ _)
        (J.pairingTranspose_comp_pairingTranspose _ _)).f n).hom (boundaryChain X B φ β)) =
      ((J.pairingComplexMap (𝟙 _) (J.formDualComplexMap (antidiag X B))).f n).hom
        ((((J.pairingComplex _ _).homotopyFixedPointsπ (J.pairingTranspose _ _)
          (J.pairingTranspose_comp_pairingTranspose _ _)).f n).hom β) := by
  refine pairingComplex_X_ext fun a b h x y ↦ ?_
  have hT {K : ChainComplex (ModuleCat.{v} R) ℤ} (ψ : K ⟶ X ⊞ (B ⊞ B))
      (φ : (J.symmetricPairingComplex (J.formDualComplex K)).X n)
      (y : (J.formDualComplex (X ⊞ (B ⊞ B))).X b) :
      (((J.pairingComplex _ _).homotopyFixedPointsπ (J.pairingTranspose _ _)
        (J.pairingTranspose_comp_pairingTranspose _ _)).f n).hom
          (((J.symmetricPairingComplexMap (J.formDualComplexMap ψ)).f n).hom φ) a b ⟨h⟩
            (((J.formDualComplexMap biprod.snd ≫ J.formDualComplexMap (foldMap _ _)).f a).hom x) y =
        (((J.pairingComplex _ _).homotopyFixedPointsπ (J.pairingTranspose _ _)
          (J.pairingTranspose_comp_pairingTranspose _ _)).f n).hom φ a b ⟨h⟩
            (((J.formDualComplexMap (ψ ≫ foldMap _ _ ≫ biprod.snd)).f a).hom x)
              (((J.formDualComplexMap ψ).f b).hom y) := by
    rw [homotopyFixedPointsπ_f_symmetricPairingComplexMap_f_apply]
    simp [formDualComplexMap_comp]
  have h₁ : biprod.inl ≫ foldMap X B ≫ biprod.snd = 0 := by simp [foldMap]
  have h₂ : (biprod.inl ≫ biprod.inr) ≫ foldMap X B ≫ biprod.snd = 𝟙 _ := by simp [foldMap]
  have h₃ : (biprod.inr ≫ biprod.inr) ≫ foldMap X B ≫ biprod.snd = 𝟙 _ := by simp [foldMap]
  have h₄ : antidiag X B = biprod.inl ≫ biprod.inr - biprod.inr ≫ biprod.inr := by simp [antidiag]
  rw [pairingComplexMap_f_apply, pairingComplexMap_f_apply]
  simp only [boundaryChain, map_add, map_sub]
  rw [pairingComplex_X_add_apply, pairingComplex_X_sub_apply]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, _root_.add_apply, _root_.sub_apply]
  rw [hT, hT, hT, h₁, h₂, h₃, h₄]
  simp

variable (φ : (J.symmetricPairingComplex (J.formDualComplex X)).cycles n)
  (β : (J.symmetricPairingComplex (J.formDualComplex B)).cycles n)

/-- The cycle `φ ⊕ β ⊕ -β` on `X ⊞ (B ⊞ B)`, for cycles `φ` and `β`. -/
private def boundaryCycle :
    (J.symmetricPairingComplex (J.formDualComplex (X ⊞ (B ⊞ B)))).cycles n :=
  (cyclesMap (J.symmetricPairingComplexMap (J.formDualComplexMap biprod.inl)) n).hom φ +
    ((cyclesMap (J.symmetricPairingComplexMap
        (J.formDualComplexMap (biprod.inl ≫ biprod.inr))) n).hom β -
      (cyclesMap (J.symmetricPairingComplexMap
        (J.formDualComplexMap (biprod.inr ≫ biprod.inr))) n).hom β)

private lemma iCycles_boundaryCycle :
    ((J.symmetricPairingComplex _).iCycles n).hom (boundaryCycle X B φ β) =
      boundaryChain X B (((J.symmetricPairingComplex _).iCycles n).hom φ)
        (((J.symmetricPairingComplex _).iCycles n).hom β) := by
  simp only [boundaryCycle, boundaryChain, map_add, map_sub,
    addCommGrpCat_iCycles_cyclesMap_apply]

private lemma homologyπ_boundaryCycle :
    ((J.symmetricPairingComplex _).homologyπ n).hom (boundaryCycle X B φ β) =
      (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap biprod.inl)) n).hom
          (((J.symmetricPairingComplex _).homologyπ n).hom φ) +
        ((homologyMap (J.symmetricPairingComplexMap
            (J.formDualComplexMap (biprod.inl ≫ biprod.inr))) n).hom
              (((J.symmetricPairingComplex _).homologyπ n).hom β) -
          (homologyMap (J.symmetricPairingComplexMap
            (J.formDualComplexMap (biprod.inr ≫ biprod.inr))) n).hom
              (((J.symmetricPairingComplex _).homologyπ n).hom β)) := by
  simp only [boundaryCycle, map_add, map_sub, addCommGrpCat_homologyMap_homologyπ_apply]

end Boundary

variable {n : ℕ} {X B : J.SymmetricPoincareComplex n}

/-! ### Gluing -/

/-- **Gluing in the degreewise split case.** Let `f : X ⊞ (B ⊞ B) ⟶ W` be the chain map of a
Poincaré pair with boundary `X ⊕ (B ⊕ -B)`. If the restriction of `f` to the antidiagonal of `B ⊞ B`
is split injective in every degree, then `X` is a boundary. -/
private theorem exists_boundary_eq_of_retraction {W : ChainComplex (ModuleCat.{v} R) ℤ}
    (hW : ∀ i : ℤ, i < 0 ∨ (n : ℤ) + 1 < i → IsZero (W.X i))
    [∀ i, Module.Finite R (W.X i)] [∀ i, Module.Projective R (W.X i)]
    (f : X.complex ⊞ (B.complex ⊞ B.complex) ⟶ W) (r : ∀ i, W.X i ⟶ B.complex.X i)
    (hr : ∀ i, (antidiag X.complex B.complex ≫ f).f i ≫ r i = 𝟙 _)
    (η : (J.relativeSymmetricPairingComplex (J.formDualComplexMap f)).homology ((n : ℤ) + 1))
    (hη : (homotopyCofiber.homologyδ (J.symmetricPairingComplexMap (J.formDualComplexMap f))
        (fun j ↦ ⟨j + 1, rfl⟩) ((n : ℤ) + 1) n rfl).hom η =
          (X.orthogonalSum (B.orthogonalSum (-B))).form)
    (hη' : IsRelativePoincare (J.formDualComplexMap f) rfl η) :
    ∃ P : J.SymmetricPoincarePair n, P.boundary = X := by
  obtain ⟨E, π, hπ, σ, h, hq⟩ := exists_quotient_of_retraction f r hr
  obtain ⟨φX, hφX⟩ := addCommGrpCat_homologyπ_surjective _ _ X.form
  obtain ⟨φB, hφB⟩ := addCommGrpCat_homologyπ_surjective _ _ B.form
  -- Represent `η` by a relative cycle whose boundary is the cycle `φX ⊕ φB ⊕ -φB`.
  obtain ⟨z, rfl, hz⟩ := homotopyCofiber.addCommGrpCat_exists_homologyπ_eq
    (J.symmetricPairingComplexMap (J.formDualComplexMap f)) (fun j ↦ ⟨j + 1, rfl⟩) rfl η
    (boundaryCycle X.complex B.complex φX φB) (by
      rw [hη, homologyπ_boundaryCycle, hφX, hφB]
      simp only [SymmetricPoincareComplex.orthogonalSum_form, SymmetricPoincareComplex.neg_form,
        homologyMap_symmetricPairingComplexMap_formDualComplexMap_comp_apply, map_add,
        map_neg, sub_eq_add_neg]
      rfl) -- negation does not change the underlying complex of `B`
  rw [iCycles_boundaryCycle] at hz
  have key := exists_isRelativePoincare_of_splitting (J := J) (g := J.formDualComplexMap f)
    (g'' := J.formDualComplexMap h) (s := J.formDualComplexMap biprod.snd)
    (v := J.formDualComplexMap biprod.inl) (J.formDualComplexSplitting σ)
    (J.formDualComplexSplitting fun i ↦
      (antidiagSplitting X.complex B.complex).map (eval _ _ i))
    (J.formDualComplexSplitting fun i ↦
      (ShortComplex.Splitting.ofHasBinaryBiproduct X.complex B.complex).map (eval _ _ i))
    (formDualComplexMap_comp _ _).symm
    ((formDualComplexMap_comp _ _).symm.trans
      ((congrArg J.formDualComplexMap hq).trans (formDualComplexMap_comp _ _)))
    rfl z φX ((cyclesMap ((J.pairingComplex _ _).homotopyFixedPointsπ (J.pairingTranspose _ _)
          (J.pairingTranspose_comp_pairingTranspose _ _)) n).hom φB) ?_ ?_ hη' ?_
  · rw [← formDualComplexMap_comp] at key
    obtain ⟨θ, hθ, hθ'⟩ := key
    -- The terms of `E` are direct summands of those of `W`.
    have hσ (i : ℤ) : (π.f i).hom ∘ₗ (σ i).s.hom = LinearMap.id :=
      congrArg ModuleCat.Hom.hom (σ i).s_g
    have hE (i : ℤ) : Function.Surjective (π.f i).hom :=
      Function.RightInverse.surjective (LinearMap.congr_fun (hσ i))
    have hE₀ (i : ℤ) (hi : i < 0 ∨ (n : ℤ) + 1 < i) : IsZero (E.X i) := by
      have := ModuleCat.subsingleton_of_isZero (hW i hi)
      have := (hE i).subsingleton
      exact ModuleCat.isZero_of_subsingleton _
    exact ⟨⟨X, E, hE₀, fun i ↦ .of_surjective _ (hE i), fun i ↦ .of_split _ _ (hσ i),
      biprod.inl ≫ h, θ, hθ.trans hφX, hθ'⟩, rfl⟩
  · exact hz ▸ symmetricPairingComplexMap_foldMap_boundaryChain _ _ _ _
  · rw [addCommGrpCat_iCycles_cyclesMap_apply]
    exact hz ▸ pairingComplexMap_foldMap_boundaryChain _ _ _ _
  · have h := (isPoincare_iff _).1 B.isPoincare
    rwa [← hφB, symmetricPairingHomologyForget_homologyπ] at h

/-- **Gluing a Poincaré pair along part of its boundary.** Let `X` and `B` be symmetric Poincaré
complexes. If a quasi-isomorphism carries the symmetric structure of `X ⊕ (B ⊕ -B)` to that of the
boundary of a Poincaré pair, then `X` is the boundary of a Poincaré pair. -/
theorem exists_boundary_eq_of_orthogonalSum_orthogonalSum_neg_self (P : J.SymmetricPoincarePair n)
    (φ : (X.orthogonalSum (B.orthogonalSum (-B))).complex ⟶ P.boundary.complex) [QuasiIso φ]
    (hφ : (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap φ)) n).hom
      (X.orthogonalSum (B.orthogonalSum (-B))).form = P.boundary.form) :
    ∃ P' : J.SymmetricPoincarePair n, P'.boundary = X := by
  -- Negation does not change the underlying complex, so `C` is `X ⊞ (B ⊞ B)` by definition.
  let C := (X.orthogonalSum (B.orthogonalSum (-B))).complex
  have hCf : ∀ i, Module.Finite R (C.X i) := (X.orthogonalSum (B.orthogonalSum (-B))).finite
  have hCp : ∀ i, Module.Projective R (C.X i) :=
    (X.orthogonalSum (B.orthogonalSum (-B))).projective
  have hC := (X.orthogonalSum (B.orthogonalSum (-B))).isZero_X
  -- Adding the contractible cone of `𝟙 C` to the target makes the chain map degreewise split.
  let T := homotopyCofiber (𝟙 C)
  have hTf (i : ℤ) : Module.Finite R (T.X i) :=
    .equiv (homotopyCofiber.XEquiv (𝟙 C) (show (down ℤ).Rel i (i - 1) by simp)).symm
  have hTp (i : ℤ) : Module.Projective R (T.X i) :=
    .of_equiv (homotopyCofiber.XEquiv (𝟙 C) (show (down ℤ).Rel i (i - 1) by simp)).symm
  have hT (i : ℤ) (hi : i < 0 ∨ (n : ℤ) + 1 < i) : IsZero ((T ⊞ P.complex).X i) :=
    (isZero_X_biprod_iff _ _ i).2 ⟨homotopyCofiber.isZero_X (𝟙 C) i (hC i (by omega))
      fun j hj ↦ hC j (by have : j + 1 = i := hj; omega), P.isZero_X i hi⟩
  have : QuasiIso (biprod.snd : T ⊞ P.complex ⟶ P.complex) :=
    ((ShortComplex.Splitting.ofHasBinaryBiproduct T P.complex).shortExact).quasiIso_g_iff.2
      (homotopyCofiber.acyclic_id C fun j ↦ ⟨j + 1, rfl⟩)
  obtain ⟨η, hη, hη'⟩ := P.exists_isRelativePoincare_of_quasiIso (fun i hi ↦ hT i (.inl hi)) φ hφ
    (biprod.lift (homotopyCofiber.inr (𝟙 C)) (φ ≫ P.hom)) biprod.snd (biprod.lift_snd _ _)
  refine exists_boundary_eq_of_retraction hT _ (fun i ↦ (biprod.fst : T ⊞ P.complex ⟶ T).f i ≫
    homotopyCofiber.sndX (𝟙 C) i ≫ (antidiagSplitting X.complex B.complex).r.f i) (fun i ↦ ?_)
      η hη hη'
  have h₁ := congr(($(biprod.lift_fst (homotopyCofiber.inr (𝟙 C)) (φ ≫ P.hom))).f i)
  have h₂ := congr(($((antidiagSplitting X.complex B.complex).f_r)).f i)
  rw [comp_f] at h₁ h₂
  rw [comp_f, Category.assoc, reassoc_of% h₁, homotopyCofiber.inr_f,
    homotopyCofiber.inrX_sndX_assoc]
  exact h₂

end SymmetricPoincarePair
end TauCeti.ModuleWithInvolution
