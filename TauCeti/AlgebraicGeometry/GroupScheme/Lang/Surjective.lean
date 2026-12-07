/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import TauCeti.AlgebraicGeometry.GroupScheme.Lang.Etale
public import TauCeti.AlgebraicGeometry.GroupScheme.Lang.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.GroupScheme.Surjective.UniversallyOpen
import TauCeti.AlgebraicGeometry.Morphisms.Epi
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Lang's theorem for commutative group schemes over a finite field

Let `k` be a finite field with `q` elements and `G` a commutative group scheme over `k`, locally
of finite presentation and geometrically connected, with `q`-power Frobenius `F`. **Lang's
theorem** says that the Lang map `L = F − id` of `G` is surjective. With the étaleness of `L` and
the description of its kernel as the constant group `G(k)`, it makes `L` an étale `G(k)`-torsor,
the Lang torsor of `G`, finite when `G` is of finite type.

The Lang map is étale (`TauCeti.GroupScheme.etale_langMap`), hence universally open. A universally
open homomorphism `G ⟶ H` of group schemes locally of finite type over a field, with `H`
geometrically connected, is surjective (`TauCeti.GroupScheme.surjective_of_universallyOpen`): its
base change to an algebraic closure `K` is open onto the connected group scheme `H_K`, hence
surjective (`TauCeti.GroupScheme.surjective_of_isOpen_range`), because its image is an open
subgroup, which is closed since its translates by the `K`-points of `H_K` cover `H_K`.
Surjectivity descends from `K` to `k`. The same argument applies to `F ≫ ψ − id` for every
endomorphism `ψ` of `G`, which is étale as well; for `ψ = F ^ (n - 1)` this is Lang's theorem for
the `q ^ n`-power Frobenius `F ^ n`.

With the cartesian square `G ×_{L, G, L} G ≅ ker L × G`
(`TauCeti.GroupScheme.isPullback_langMap`), this makes `L` a torsor under the constant group
`G(k)`, the kernel of `L`, which is the disjoint union of copies of `Spec k` indexed by the
`k`-rational points of `G` (`TauCeti.GroupScheme.isIso_sigmaDesc_langKernelLift`).

Since `L ∘ N = F ^ n − id` for the norm `N = 1 + F + ⋯ + F^{n-1}`, the norm is surjective for
`n ≠ 0`. On rational points this gives the surjectivity of the norm `G(E) → G(k)` for every
finite extension `E` of `k`: a point of `G(k)` lifts through `N` to a point with values in an
algebraic closure of `k`, which is fixed by `F ^ n` and so is defined over `E`.

Connectedness is needed: for the constant group `ℤ/2` over `k`, Frobenius is the identity and the
Lang map is zero.

## Main results

* `TauCeti.GroupScheme.surjective_qPowerFrobeniusCommGrpHom_comp_sub_id`: the endomorphism
  `F ≫ ψ − id` of a geometrically connected commutative group scheme locally of finite
  presentation over `k` is surjective, for every endomorphism `ψ`.
* `TauCeti.GroupScheme.surjective_langMap`: **Lang's theorem**, the Lang map of a geometrically
  connected commutative group scheme locally of finite presentation over `k` is surjective.
* `TauCeti.GroupScheme.surjective_frobeniusNorm`: the norm `1 + F + ⋯ + F^{n-1}` is surjective
  for `n ≠ 0`.
* `TauCeti.GroupScheme.surjective_rationalPointsNorm`: the norm `G(E) → G(k)` is surjective for
  every finite extension `E` of `k`.

## References

* S. Lang, *Algebraic groups over finite fields*, Amer. J. Math. 78 (1956), 555–563.
* J. S. Milne, *Algebraic Groups*, Cambridge Stud. Adv. Math. 170 (2017), Theorem 16.1 (Lang's
  theorem for algebraic groups over a finite field).
* G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), §1.1.3 (the Lang torsor and the character sheaves built from
  it).
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry AlgebraicGeometry.Scheme

namespace TauCeti.GroupScheme

universe u

variable (k : Type u) [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (a : ℕ)
  (ha : Nat.card k = p ^ a) (G : CommGrp (Over (Spec (CommRingCat.of k))))

/-- For every endomorphism `ψ` of a geometrically connected commutative group scheme `G` locally
of finite presentation over a finite field `k`, the endomorphism `F ≫ ψ − id` of `G` is
surjective, where `F` is the `q`-power Frobenius. -/
theorem surjective_qPowerFrobeniusCommGrpHom_comp_sub_id [LocallyOfFinitePresentation G.X.hom]
    [GeometricallyConnected G.X.hom] (ψ : G ⟶ G) :
    Surjective (qPowerFrobeniusCommGrpHom k a ha G ≫ ψ - 𝟙 G).hom.hom.hom.left := by
  have := etale_qPowerFrobeniusCommGrpHom_comp_sub_id k a ha G ψ
  -- The group scheme `(CommGrp.forget₂Grp _).obj G` has carrier `G.X`, and the image under
  -- `CommGrp.forget₂Grp _` of an endomorphism `M` of `G` has underlying morphism `M.hom.hom.hom`.
  have : LocallyOfFiniteType ((CommGrp.forget₂Grp _).obj G).X.hom :=
    inferInstanceAs (LocallyOfFiniteType G.X.hom)
  have : GeometricallyConnected ((CommGrp.forget₂Grp _).obj G).X.hom :=
    inferInstanceAs (GeometricallyConnected G.X.hom)
  have : UniversallyOpen ((CommGrp.forget₂Grp _).map
      (qPowerFrobeniusCommGrpHom k a ha G ≫ ψ - 𝟙 G)).hom.hom.left :=
    UniversallyOpen.of_flat (qPowerFrobeniusCommGrpHom k a ha G ≫ ψ - 𝟙 G).hom.hom.hom.left
  exact surjective_of_universallyOpen
    ((CommGrp.forget₂Grp _).map (qPowerFrobeniusCommGrpHom k a ha G ≫ ψ - 𝟙 G))

/-- **Lang's theorem** for commutative group schemes. The Lang map `F − id` of a geometrically
connected commutative group scheme `G` locally of finite presentation over a finite field `k` is
surjective. -/
theorem surjective_langMap [LocallyOfFinitePresentation G.X.hom]
    [GeometricallyConnected G.X.hom] : Surjective (langMap k a ha G).hom.hom.hom.left := by
  simpa [langMap_def] using surjective_qPowerFrobeniusCommGrpHom_comp_sub_id k a ha G (𝟙 G)

/-- **The norm `1 + F + ⋯ + F^{n-1}` is surjective** for `n ≠ 0`, on a geometrically connected
commutative group scheme `G` locally of finite presentation over a finite field `k`, where `F` is
the `q`-power Frobenius. -/
theorem surjective_frobeniusNorm [LocallyOfFinitePresentation G.X.hom]
    [GeometricallyConnected G.X.hom] {n : ℕ} (hn : n ≠ 0) :
    Surjective (frobeniusNorm k a ha G n).hom.hom.hom.left := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h := surjective_qPowerFrobeniusCommGrpHom_comp_sub_id k a ha G
    (End.of (qPowerFrobeniusCommGrpHom k a ha G) ^ m).asHom
  have hM : qPowerFrobeniusCommGrpHom k a ha G ≫
      (End.of (qPowerFrobeniusCommGrpHom k a ha G) ^ m).asHom - 𝟙 G =
      langMap k a ha G ≫ frobeniusNorm k a ha G (m + 1) := by
    rw [langMap_comp_frobeniusNorm, pow_succ, End.mul_asHom]
  rw [hM, CommGrp.comp_hom, Grp.comp_hom_hom, Over.comp_left] at h
  exact Surjective.of_comp (langMap k a ha G).hom.hom.hom.left _

variable (E : Type u) [Field E] [Algebra k E] [Module.Finite k E]

/-- **The norm `G(E) → G(k)` is surjective** for a finite extension `E` of a finite field `k` and
a geometrically connected commutative group scheme `G` locally of finite presentation over `k`. -/
theorem surjective_rationalPointsNorm [LocallyOfFinitePresentation G.X.hom]
    [GeometricallyConnected G.X.hom] : Function.Surjective (rationalPointsNorm k a ha G E) := by
  intro y
  let n := Module.finrank k E
  let N := (frobeniusNorm k a ha G n).hom.hom.hom
  -- A lift `t` of `y` through the norm, with values in an algebraic closure `Ω` of `k`.
  let Ω := AlgebraicClosure k
  let T := Over.mk (Spec.algebraMap k Ω)
  have : LocallyOfFiniteType (N.left ≫ G.X.hom) := by
    rw [Over.w N]
    infer_instance
  have := locallyOfFiniteType_of_comp N.left G.X.hom
  obtain ⟨t₀, ht₀⟩ := (N.left.exists_comp_eq_iff_mem_range (T.hom ≫ y.left)).2
    ((surjective_frobeniusNorm k a ha G Module.finrank_pos.ne').surj _)
  let t : T ⟶ G.X := Over.homMk t₀ (by
    rw [← Over.w N, reassoc_of% ht₀, Over.w y]
    exact Category.comp_id _)
  have ht : t ≫ N = toUnit T ≫ y := Over.OverMorphism.ext ht₀
  -- `t` is fixed by the `q ^ n`-power Frobenius of `Spec Ω`: `F ^ n (t) / t = L (N t) = L y = 1`.
  have hNL : N ≫ (langMap k a ha G).hom.hom.hom =
      (End.of (qPowerFrobeniusOver k a ha G.X) ^ n).asHom / 𝟙 G.X := by
    simpa using congrArg (fun f ↦ f.hom.hom.hom) (frobeniusNorm_comp_langMap k a ha G n)
  have hyL : y ≫ (langMap k a ha G).hom.hom.hom = 1 :=
    (exists_comp_langKernelι_iff_comp_langMap k a ha y).1 (exists_comp_langKernelι k a ha y)
  have hfix : (End.of (qPowerFrobeniusOver k a ha T) ^ n).asHom ≫ t = t := by
    have h : t ≫ N ≫ (langMap k a ha G).hom.hom.hom = 1 := by
      rw [reassoc_of% ht, hyL, comp_one]
    rwa [hNL, GrpObj.comp_div, comp_qPowerFrobeniusOver_pow, Category.comp_id, div_eq_one] at h
  -- `t` comes from a point `x ∈ G(E)` through an embedding `e : E → Ω` over `k`.
  let e : E →ₐ[k] Ω := IsAlgClosed.lift
  obtain ⟨x, hx⟩ :=
    (exists_SpecMap_comp_eq_iff_qPowerFrobeniusOver_pow_comp_eq k a ha E Ω e t).2 hfix
  let j : T ⟶ Over.mk (Spec.algebraMap k E) :=
    Over.homMk (Spec.map (CommRingCat.ofHom (e : E →+* Ω))) (by
      simp only [T, Over.mk_hom, Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        e.comp_algebraMap])
  have hjx : j ≫ x = t := Over.OverMorphism.ext hx
  -- The norm of `x` is `y`, as can be checked after extension of scalars to `Ω`.
  refine ⟨x, ?_⟩
  have : Epi j := Over.epi_of_epi_left _
  have : Epi (toUnit (Over.mk (Spec.algebraMap k E))) := Over.epi_of_epi_left _
  apply (cancel_epi (toUnit (Over.mk (Spec.algebraMap k E)))).1
  rw [toUnit_comp_rationalPointsNorm]
  apply (cancel_epi j).1
  rw [reassoc_of% hjx, ht, ← Category.assoc, comp_toUnit]

end TauCeti.GroupScheme
