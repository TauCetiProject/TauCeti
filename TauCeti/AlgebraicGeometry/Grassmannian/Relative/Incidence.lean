/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Classified
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Product
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Functor

/-!
# The incidence map of two morphisms to relative Grassmannians

Let `E` be a quasi-coherent sheaf on a scheme `X` and let `g : T ⟶ X` be a morphism. Two morphisms
`a : T ⟶ G(k, E)` and `b : T ⟶ G(l, E)` over `g` classify finite locally free quotients
`g^* E ⟶ Q_a` and `g^* E ⟶ Q_b` of ranks `k` and `l`, with kernels `K_a` and `K_b`. The *incidence
map* of `a` and `b` is the composite `K_a ⟶ g^* E ⟶ Q_b`. It vanishes if and only if `K_a` is
contained in `K_b`, that is, if and only if the quotient `Q_b` factors through `Q_a`. The order of
`a` and `b` matters: the incidence map of `b` and `a` is `K_b ⟶ Q_a`.

For `h : T' ⟶ T`, the pullback along `h` of the incidence map vanishes if and only if the incidence
map of `h ≫ a` and `h ≫ b` does. Neither `h` nor `E` need be flat: pullback along `h` preserves
cokernels, and the quotients classified by `h ≫ a` and `h ≫ b` are the pullbacks of `Q_a` and `Q_b`.

On the product over `X` of the relative Grassmannians `G(q i, E)`, any two projections have an
incidence map `K i ⟶ Q j`, from the kernel of the `i`th universal quotient to the `j`th universal
quotient. These are the *universal incidence maps*.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.grassmannianIncidenceMap`: the incidence map.
* `AlgebraicGeometry.Scheme.Modules.grassmannianProductIncidenceMap`: the universal incidence maps.

## Main results

* `AlgebraicGeometry.Scheme.Hom.grassmannianIncidenceMap_eq_zero_iff`: the incidence map vanishes
  exactly when one classified quotient factors through the other, and
  `Modules.Hom.grassmannianIncidenceMap_grassmannianClassifyingHom_eq_zero_iff`
  is the same criterion for the morphisms classifying two given quotients.
* `AlgebraicGeometry.Scheme.Hom.pullback_map_grassmannianIncidenceMap_eq_zero_iff`: the pullback of
  an incidence map vanishes exactly when the incidence map of the composites does.
* `AlgebraicGeometry.Scheme.Hom.pullback_map_grassmannianProductIncidenceMap_eq_zero_iff`:
  for each pair `i`, `j`, the pullback of `K i ⟶ Q j` along `t` vanishes if and only if the quotient
  classified by the `j`th component of `t` factors through that classified by the `i`th.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), the proof of
  Lemme 9.9.3.2, where these composites test whether quotients are nested.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

open Modules

variable {X T T' : Scheme.{u}} {E : X.Modules} [E.IsQuasicoherent] {k l : ℕ}

namespace Hom

variable (g : T ⟶ X) (a : T ⟶ grassmannian E k) (ha : a ≫ grassmannianToBase E k = g)
  (b : T ⟶ grassmannian E l) (hb : b ≫ grassmannianToBase E l = g)

/-- The **incidence map** of two morphisms `a : T ⟶ G(k, E)` and `b : T ⟶ G(l, E)` over
`g : T ⟶ X`: the inclusion into `g^* E` of the kernel of the quotient classified by `a`, followed
by the projection onto the quotient classified by `b`. -/
def grassmannianIncidenceMap :
    g.grassmannianClassifiedKernel a ha ⟶ (g.grassmannianClassifiedQuotient b hb).obj :=
  g.grassmannianClassifiedKernelι a ha ≫ g.grassmannianClassifiedQuotientπ b hb

/-- The incidence map is the inclusion of the kernel of the quotient classified by `a`, followed by
the projection onto the quotient classified by `b`. -/
theorem grassmannianIncidenceMap_def :
    g.grassmannianIncidenceMap a ha b hb =
      g.grassmannianClassifiedKernelι a ha ≫ g.grassmannianClassifiedQuotientπ b hb :=
  (rfl)

/-- The incidence map of a morphism with itself is zero. -/
@[simp]
theorem grassmannianIncidenceMap_self : g.grassmannianIncidenceMap a ha a ha = 0 := by
  rw [grassmannianIncidenceMap_def, grassmannianClassifiedKernelι_grassmannianClassifiedQuotientπ]

/-- **The incidence map vanishes exactly when the quotients are nested**: the incidence map of `a`
and `b` is zero if and only if the quotient of `g^* E` classified by `b` factors through the
quotient classified by `a`. -/
theorem grassmannianIncidenceMap_eq_zero_iff :
    g.grassmannianIncidenceMap a ha b hb = 0 ↔
      ∃ r, g.grassmannianClassifiedQuotientπ a ha ≫ r = g.grassmannianClassifiedQuotientπ b hb := by
  rw [grassmannianIncidenceMap_def]
  refine ⟨fun h ↦ ?_, fun ⟨r, hr⟩ ↦ by simp [← hr]⟩
  exact ⟨_, (CokernelCofork.IsColimit.desc' (g.isColimitGrassmannianClassifiedQuotient a ha) _
    h).property⟩

section Pullback

variable {g} (h : T' ⟶ T) {g' : T' ⟶ X} {a' : T' ⟶ grassmannian E k}
  (ha' : a' ≫ grassmannianToBase E k = g') {b' : T' ⟶ grassmannian E l}
  (hb' : b' ≫ grassmannianToBase E l = g')

/-- **Base change of the vanishing of the incidence map.** For `h : T' ⟶ T`, the pullback along `h`
of the incidence map of `a` and `b` vanishes if and only if the incidence map of `h ≫ a` and `h ≫ b`
vanishes. The morphism `h` need not be flat. -/
theorem pullback_map_grassmannianIncidenceMap_eq_zero_iff (haa : h ≫ a = a') (hbb : h ≫ b = b') :
    (Modules.pullback h).map (g.grassmannianIncidenceMap a ha b hb) = 0 ↔
      g'.grassmannianIncidenceMap a' ha' b' hb' = 0 := by
  have hg : h ≫ g = g' := by rw [← ha, reassoc_of% haa, ha']
  -- The classified quotients commute with base change, compatibly with the projections.
  let eA := grassmannianClassifiedQuotientPullbackIso h hg a ha ha' haa
  let eB := grassmannianClassifiedQuotientPullbackIso h hg b hb hb' hbb
  let i := (Modules.pullbackCongr hg).symm.app E ≪≫ (Modules.pullbackComp h g).symm.app E
  have hA : i.homCongr eA (g'.grassmannianClassifiedQuotientπ a' ha') =
      (Modules.pullback h).map (g.grassmannianClassifiedQuotientπ a ha) := by
    simp [i, eA, Modules.Hom.pullbackOfEq_def]
  have hB : i.homCongr eB (g'.grassmannianClassifiedQuotientπ b' hb') =
      (Modules.pullback h).map (g.grassmannianClassifiedQuotientπ b hb) := by
    simp [i, eB, Modules.Hom.pullbackOfEq_def]
  -- So factorizations of the quotients for `h ≫ a` and `h ≫ b` are those of the pullbacks.
  have hfac : (∃ r, g'.grassmannianClassifiedQuotientπ a' ha' ≫ r =
        g'.grassmannianClassifiedQuotientπ b' hb') ↔
      ∃ r, (Modules.pullback h).map (g.grassmannianClassifiedQuotientπ a ha) ≫ r =
        (Modules.pullback h).map (g.grassmannianClassifiedQuotientπ b hb) :=
    (eA.homCongr eB).exists_congr fun r ↦ by
      rw [← (i.homCongr eB).apply_eq_iff_eq, i.homCongr_comp eA eB, hA, hB]
  -- Pullback preserves cokernels, so `h^* Q_a` is the cokernel of `h^* K_a ⟶ h^* g^* E`.
  have hw : (Modules.pullback h).map (g.grassmannianClassifiedKernelι a ha) ≫
      (Modules.pullback h).map (g.grassmannianClassifiedQuotientπ a ha) = 0 := by
    simp [← Functor.map_comp]
  have hc := isColimitCoforkMapOfIsColimit' (Modules.pullback h)
    (g.grassmannianClassifiedKernelι_grassmannianClassifiedQuotientπ a ha)
    (g.isColimitGrassmannianClassifiedQuotient a ha)
  rw [grassmannianIncidenceMap_eq_zero_iff, hfac, grassmannianIncidenceMap_def, Functor.map_comp]
  refine ⟨fun H ↦ ?_, fun ⟨r, hr⟩ ↦ by rw [← hr, reassoc_of% hw, zero_comp]⟩
  obtain ⟨r, hr⟩ := CokernelCofork.IsColimit.desc' hc _ H
  rw [Cofork.π_ofπ] at hr
  exact ⟨r, hr⟩

end Pullback

end Hom

namespace Modules.Hom

variable {g : T ⟶ X} {Q Q' : FiniteLocallyFreeSheaf T} (p : (Modules.pullback g).obj E ⟶ Q.obj)
  [Epi p] (hk : ∀ x, Q.rank x = k) (p' : (Modules.pullback g).obj E ⟶ Q'.obj) [Epi p']
  (hl : ∀ x, Q'.rank x = l)

/-- The incidence map of the morphisms classifying two quotients `p` and `p'` of `g^* E` vanishes
if and only if `p'` factors through `p`. -/
@[simp]
theorem grassmannianIncidenceMap_grassmannianClassifyingHom_eq_zero_iff :
    g.grassmannianIncidenceMap (p.grassmannianClassifyingHom hk)
        (p.grassmannianClassifyingHom_toBase hk) (p'.grassmannianClassifyingHom hl)
        (p'.grassmannianClassifyingHom_toBase hl) = 0 ↔
      ∃ r, p ≫ r = p' := by
  -- Both classified quotients are the given ones, compatibly with the projections.
  let e := p.grassmannianClassifiedQuotientIso hk
  let e' := p'.grassmannianClassifiedQuotientIso hl
  have hp : (Iso.refl _).homCongr e (g.grassmannianClassifiedQuotientπ
      (p.grassmannianClassifyingHom hk) (p.grassmannianClassifyingHom_toBase hk)) = p := by
    simp [e]
  have hp' : (Iso.refl _).homCongr e' (g.grassmannianClassifiedQuotientπ
      (p'.grassmannianClassifyingHom hl) (p'.grassmannianClassifyingHom_toBase hl)) = p' := by
    simp [e']
  rw [Scheme.Hom.grassmannianIncidenceMap_eq_zero_iff]
  refine (e.homCongr e').exists_congr fun r ↦ ?_
  rw [← ((Iso.refl _).homCongr e').apply_eq_iff_eq, (Iso.refl _).homCongr_comp e e', hp, hp']

end Modules.Hom

section Product

variable {n : ℕ}

/-- The **universal incidence map** `K i ⟶ Q j` on the product of the relative Grassmannians
`G(q i, E)`: the inclusion of the kernel of the `i`th universal quotient into the pullback of `E`,
followed by the projection onto the `j`th universal quotient. -/
abbrev Modules.grassmannianProductIncidenceMap (E : X.Modules) [E.IsQuasicoherent] (q : Fin n → ℕ)
    (i j : Fin n) :
    (E.grassmannianProduct q).hom.grassmannianClassifiedKernel (E.grassmannianProductπ q i)
        (E.grassmannianProductπ_toBase q i) ⟶
      ((E.grassmannianProduct q).hom.grassmannianClassifiedQuotient (E.grassmannianProductπ q j)
        (E.grassmannianProductπ_toBase q j)).obj :=
  (E.grassmannianProduct q).hom.grassmannianIncidenceMap (E.grassmannianProductπ q i)
    (E.grassmannianProductπ_toBase q i) (E.grassmannianProductπ q j)
    (E.grassmannianProductπ_toBase q j)

variable {q : Fin n → ℕ}

/-- The pullback along `t` of the incidence map `K i ⟶ Q j` vanishes if and only if the quotient
classified by the `j`th component of `t` factors through that classified by the `i`th. -/
theorem Hom.pullback_map_grassmannianProductIncidenceMap_eq_zero_iff
    (t : T ⟶ (E.grassmannianProduct q).left) (i j : Fin n) :
    (Modules.pullback t).map (E.grassmannianProductIncidenceMap q i j) = 0 ↔
      ∃ r, (t ≫ (E.grassmannianProduct q).hom).grassmannianClassifiedQuotientπ
          (t ≫ E.grassmannianProductπ q i) (by simp) ≫ r =
        (t ≫ (E.grassmannianProduct q).hom).grassmannianClassifiedQuotientπ
          (t ≫ E.grassmannianProductπ q j) (by simp) := by
  rw [Hom.pullback_map_grassmannianIncidenceMap_eq_zero_iff
      (g' := t ≫ (E.grassmannianProduct q).hom) _ _ _ _ t (by simp) (by simp) rfl rfl,
    Hom.grassmannianIncidenceMap_eq_zero_iff]

end Product

end AlgebraicGeometry.Scheme
