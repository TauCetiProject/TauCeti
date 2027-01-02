/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCofiber.HomologySequence
public import TauCeti.Algebra.Homology.Involution.WuClass
public import TauCeti.CategoryTheory.Preadditive.Comma
import TauCeti.Algebra.Homology.ModuleCat.HomotopyCofiber

/-!
# Symmetric structures on pairs and the relative Wu class

Let `J` be a module with involution on `M` over a ring `R`, and write `S(K) = Hom_R(K, DK)^{hC₂}`
for the complex of symmetric structures of a chain complex `K` of left `R`-modules
(`TauCeti.ModuleWithInvolution.symmetricPairingComplex`).

**Relative structures.** For a chain map `g : K' ⟶ K`, the *relative complex*
(`TauCeti.ModuleWithInvolution.relativeSymmetricPairingComplex`) is the mapping cone of the pullback
`S(K) ⟶ S(K')`. A class in its homology of degree `n + 1` is represented by a cycle `φ` of `S(K)`
of degree `n` and an element `ψ` of `S(K')` of degree `n + 1` which bounds the pullback of `φ`, up
to sign. For a chain map `f : C ⟶ C'`, take `g = Df : DC' ⟶ DC`. When the bidual maps of `C` and
`C'` are isomorphisms, these classes are Ranicki's `(n + 1)`-dimensional relative symmetric
structures `(δφ, φ)` on `f`, that is, the classes of degree `n` in the homotopy fibre of
`Hom_R(DC, C)^{hC₂} ⟶ Hom_R(DC', C')^{hC₂}`: the cone is the homotopy fibre shifted by one degree.
The homology sequence of the cone (`HomologicalComplex.homotopyCofiber.homologyδ`) sends the class
of `(φ, ψ)` to its *boundary* `[φ]`.

**The algebraic Thom construction.** Let `i : K'' ⟶ K'` be a chain map and `h` a null-homotopy of
`i ≫ g`. As homotopic chain maps induce homotopic maps on symmetric structures
(`Homotopy.symmetricPairingComplexMap`), `h` gives a chain map from the relative complex of `g` to
`S(K'')` (`TauCeti.ModuleWithInvolution.symmetricThomMap`). For `g = Df` we take the dual of the
inclusion of `C'` into the mapping cone of `f`, whose composite with `Df` is null-homotopic. The
result is Ranicki's symmetric structure `δφ/φ` on the mapping cone of `f`.

**The relative Wu class.** Put `Hⁿ(f) = H_(-n)(D(cone f))`. The *relative Wu class*
`Hⁿ(f) → H_T⁰(C₂; M)` of an `n`-dimensional relative structure on `f`
(`TauCeti.ModuleWithInvolution.relativeWuClass`) is the Wu class of its algebraic Thom construction.
A pair is *even* when it vanishes. For every `x` in `Hⁿ(C)` there is a `y` in `Hⁿ⁺¹(f)`, independent
of the relative structure, at which the relative Wu class takes the value of the Wu class of the
boundary at `x`. So **the boundary of an even pair is even**
(`TauCeti.ModuleWithInvolution.wuClass_homologyδ_eq_zero_of_relativeWuClass_eq_zero`), as is needed
for even complexes to have a cobordism relation of their own.

## Main definitions

* `TauCeti.ModuleWithInvolution.relativeSymmetricPairingComplex`: the mapping cone of
  `S(K) ⟶ S(K')`, and `TauCeti.ModuleWithInvolution.relativeSymmetricPairingComplexMap`: its
  functoriality for the duals of maps of pairs.
* `TauCeti.ModuleWithInvolution.relativeOrthogonalSum`: the orthogonal sum of relative symmetric
  structures.
* `TauCeti.ModuleWithInvolution.symmetricThomMap`: the algebraic Thom construction.
* `TauCeti.ModuleWithInvolution.relativeWuClass`: the relative Wu class.

## Main results

* `TauCeti.ModuleWithInvolution.exists_homologyδ_eq_iff`: a symmetric class is the boundary of a
  relative one if and only if its pullback along `g` vanishes.
* `TauCeti.ModuleWithInvolution.exists_symmetricFormClass_eq_homologyδ`: the boundary of a relative
  class of degree `1` is the class of a symmetric form if `K` vanishes in negative degrees.
* `TauCeti.ModuleWithInvolution.symmetricThomMap_f_coeff_zero_apply`,
  `TauCeti.ModuleWithInvolution.symmetricThomMap_f_coeff_succ_apply`: the algebraic
  Thom construction on elements.
* `TauCeti.ModuleWithInvolution.relativeWuClass_homologyMap_inr`: the relative Wu class of a
  structure on `C'` is its Wu class on the image of `Hⁿ(f)` in `Hⁿ(C')`.
* `TauCeti.ModuleWithInvolution.exists_relativeWuClass_homologyπ_eq`: on classes given by cycles of
  `DC'` which vanish on `C`, the relative Wu class is given by the diagonal values of the component
  `ψ` of a relative cycle.
* `TauCeti.ModuleWithInvolution.exists_relativeWuClass_eq_wuClass_homologyδ`: every value of the
  Wu class of the boundary is a value of the relative Wu class, at a class which does not depend on
  the relative structure.
* `TauCeti.ModuleWithInvolution.relativeWuClass_eq_zero_iff_wuClass_homologyδ_eq_zero`: if
  `Hⁿ⁺¹(C') → Hⁿ⁺¹(C)` is injective, then the relative Wu class of a relative structure vanishes if
  and only if the Wu class of its boundary does.
* `TauCeti.ModuleWithInvolution.quasiIso_relativeSymmetricPairingComplexMap`: homotopy invariance of
  the relative complex.
* `TauCeti.ModuleWithInvolution.homologyMap_relativeSymmetricPairingComplexMap_comp_homologyδ`,
  `TauCeti.ModuleWithInvolution.relativeWuClass_homologyMap_relativeSymmetricPairingComplexMap`:
  naturality of the boundary and of the relative Wu class in the pair.
* `TauCeti.ModuleWithInvolution.homologyδ_relativeOrthogonalSum`: the boundary of an orthogonal sum
  is the orthogonal sum of the boundaries.
* `TauCeti.ModuleWithInvolution.relativeWuClass_relativeOrthogonalSum_eq_zero_iff`: the relative Wu
  class of an orthogonal sum vanishes if and only if those of both summands do.

## References

* A. Ranicki, *The algebraic theory of surgery I. Foundations*, Proc. London Math. Soc. (3) 40
  (1980), 87–192, §1 (Wu classes, relative `Q`-groups) and §3 (symmetric pairs, the algebraic Thom
  construction and even pairs).
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Definition 1.2.19 and Remark 1.2.21.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex ComplexShape

universe u v

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  (J : ModuleWithInvolution R M) {K K' K'' : ChainComplex (ModuleCat.{v} R) ℤ}

/-! ### The relative complex -/

/-- The **relative complex of symmetric structures** of a chain map `g : K' ⟶ K`: the mapping cone
of the pullback `Hom_R(K, DK)^{hC₂} ⟶ Hom_R(K', DK')^{hC₂}` along `g`. In degree `n + 1` it consists
of pairs `(φ, ψ)` of an element `φ` of `Hom_R(K, DK)^{hC₂}` of degree `n` and an element `ψ` of
`Hom_R(K', DK')^{hC₂}` of degree `n + 1`. It is an abbreviation, so that the API of mapping cones
applies to it. -/
abbrev relativeSymmetricPairingComplex (g : K' ⟶ K) : ChainComplex AddCommGrpCat.{v} ℤ :=
  homotopyCofiber (J.symmetricPairingComplexMap g)

/-- **Exactness.** A symmetric class `q` on `K` is the boundary of a relative symmetric class on
`g : K' ⟶ K` if and only if its pullback along `g` vanishes. -/
theorem exists_homologyδ_eq_iff (g : K' ⟶ K) {m n : ℤ} (hmn : (down ℤ).Rel m n)
    (q : (J.symmetricPairingComplex K).homology n) :
    (∃ η : (J.relativeSymmetricPairingComplex g).homology m,
      (homotopyCofiber.homologyδ (J.symmetricPairingComplexMap g) (fun j ↦ ⟨j + 1, rfl⟩)
        m n hmn).hom η = q) ↔ (homologyMap (J.symmetricPairingComplexMap g) n).hom q = 0 :=
  ((ShortComplex.ab_exact_iff_function_exact _).1 (homotopyCofiber.exact_homologyδ_homologyMap
    (J.symmetricPairingComplexMap g) (fun j ↦ ⟨j + 1, rfl⟩) m n hmn) q).symm

variable {J} in
/-- Let `K` vanish in negative degrees. The boundary of the class of a relative cycle `(φ, ψ)` on
`g : K' ⟶ K`, with `φ` of degree `0`, is the class of a symmetric form on `K_0`, the component `φ₀`
of `φ`. -/
theorem exists_symmetricFormClass_eq_homologyδ {g : K' ⟶ K} (hK : ∀ i < 0, IsZero (K.X i))
    (z : (J.relativeSymmetricPairingComplex g).cycles 1) :
    ∃ (β : K.X 0 →ₗ[R] J.FormDual (K.X 0)) (hβ : J.formTranspose β = β)
      (hd : ∀ x y, β ((K.d 1 0).hom x) y = 0),
      (J.symmetricPairingCoeff K 0 0).hom ((homotopyCofiber.fstX
        (J.symmetricPairingComplexMap g) 1 0 rfl).hom
          (((J.relativeSymmetricPairingComplex g).iCycles 1).hom z)) 0 0 ⟨by simp⟩ = β ∧
      symmetricFormClass β hβ hd = (homotopyCofiber.homologyδ (J.symmetricPairingComplexMap g)
        (fun j ↦ ⟨j + 1, rfl⟩) 1 0 rfl).hom
          (((J.relativeSymmetricPairingComplex g).homologyπ 1).hom z) := by
  let w := ((J.symmetricPairingComplex K).liftCycles
    ((J.relativeSymmetricPairingComplex g).iCycles 1 ≫
      homotopyCofiber.fstX (J.symmetricPairingComplexMap g) 1 0 rfl) _ rfl (by simp)).hom z
  have hw : ((J.symmetricPairingComplex K).iCycles 0).hom w =
      (homotopyCofiber.fstX (J.symmetricPairingComplexMap g) 1 0 rfl).hom
        (((J.relativeSymmetricPairingComplex g).iCycles 1).hom z) := by
    rw [← AddCommGrpCat.comp_apply, liftCycles_i, AddCommGrpCat.comp_apply]
  obtain ⟨hβ, hd, h⟩ := exists_symmetricFormClass_eq_homologyπ hK w
  refine ⟨_, hβ, hd, by rw [hw], h.trans ?_⟩
  rw [← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply,
    homotopyCofiber.homologyπ_homologyδ]

/-! ### The algebraic Thom map -/

/-- A null-homotopy of `i ≫ g` induces one of the composite of the pullbacks along `g` and `i`. -/
private def symmetricPairingComplexMapHomotopyZero {i : K'' ⟶ K'} {g : K' ⟶ K}
    (h : Homotopy (i ≫ g) 0) :
    Homotopy (J.symmetricPairingComplexMap g ≫ J.symmetricPairingComplexMap i) 0 :=
  (Homotopy.ofEq (J.symmetricPairingComplexMap_comp i g).symm).trans <|
    (h.symmetricPairingComplexMap J).trans (.ofEq (J.symmetricPairingComplexMap_zero K K''))

/-- The **algebraic Thom construction**: for chain maps `i : K'' ⟶ K'` and `g : K' ⟶ K` and a
null-homotopy `h` of `i ≫ g`, the chain map from the relative complex of `g` to
`Hom_R(K'', DK'')^{hC₂}` which is the pullback along `i` on `Hom_R(K', DK')^{hC₂}` and the homotopy
induced by `h` on `Hom_R(K, DK)^{hC₂}`. -/
def symmetricThomMap {i : K'' ⟶ K'} {g : K' ⟶ K} (h : Homotopy (i ≫ g) 0) :
    J.relativeSymmetricPairingComplex g ⟶ J.symmetricPairingComplex K'' :=
  homotopyCofiber.desc _ (J.symmetricPairingComplexMap i)
    (J.symmetricPairingComplexMapHomotopyZero h)

/-- On `Hom_R(K', DK')^{hC₂}` the algebraic Thom construction is the pullback along `i`. -/
@[reassoc (attr := simp)]
theorem inr_symmetricThomMap {i : K'' ⟶ K'} {g : K' ⟶ K} (h : Homotopy (i ≫ g) 0) :
    homotopyCofiber.inr (J.symmetricPairingComplexMap g) ≫ J.symmetricThomMap h =
      J.symmetricPairingComplexMap i :=
  homotopyCofiber.inr_desc _ _ _

/-- On `Hom_R(K', DK')^{hC₂}` the algebraic Thom construction is the pullback along `i`, in every
degree. -/
@[reassoc (attr := simp)]
theorem inrX_symmetricThomMap_f {i : K'' ⟶ K'} {g : K' ⟶ K} (h : Homotopy (i ≫ g) 0) (n : ℤ) :
    homotopyCofiber.inrX (J.symmetricPairingComplexMap g) n ≫ (J.symmetricThomMap h).f n =
      (J.symmetricPairingComplexMap i).f n :=
  homotopyCofiber.inrX_desc_f _ _ _ _

/-- On `Hom_R(K, DK)^{hC₂}` the algebraic Thom construction is the homotopy induced by `h`. -/
@[reassoc (attr := simp)]
theorem inlX_symmetricThomMap_f {i : K'' ⟶ K'} {g : K' ⟶ K} (h : Homotopy (i ≫ g) 0) {m n : ℤ}
    (hnm : (down ℤ).Rel n m) :
    homotopyCofiber.inlX (J.symmetricPairingComplexMap g) m n hnm ≫ (J.symmetricThomMap h).f n =
      (h.symmetricPairingComplexMap J).hom m n := by
  rw [symmetricThomMap, homotopyCofiber.inlX_desc_f]
  simp [symmetricPairingComplexMapHomotopyZero]

/-- The algebraic Thom construction sends `(φ, ψ)` to the sum of the image of `φ` under the homotopy
induced by `h` and the pullback of `ψ` along `i`. -/
theorem symmetricThomMap_f {i : K'' ⟶ K'} {g : K' ⟶ K} (h : Homotopy (i ≫ g) 0) {m n : ℤ}
    (hnm : (down ℤ).Rel n m) :
    (J.symmetricThomMap h).f n =
      homotopyCofiber.fstX (J.symmetricPairingComplexMap g) n m hnm ≫
          (h.symmetricPairingComplexMap J).hom m n +
        homotopyCofiber.sndX (J.symmetricPairingComplexMap g) n ≫
          (J.symmetricPairingComplexMap i).f n := by
  refine homotopyCofiber.ext_from_X _ m n hnm ?_ ?_ <;> simp

/-! ### The algebraic Thom construction on elements, and its Wu class -/

section Wu

variable {J} {i : K'' ⟶ K'} {g : K' ⟶ K} (h : Homotopy (i ≫ g) 0)

/-- **The underlying pairing of the algebraic Thom construction.** Let `η` be an element of the cone
of `Hom_R(K, DK)^{hC₂} ⟶ Hom_R(K', DK')^{hC₂}` with components `φ` and `ψ`. The coefficient in
position `0` of its image is `ψ₀(i x, i y) + (-1)^(l + p) φ₀(g i x, h y)`, for `x` of degree `p`. -/
theorem symmetricThomMap_f_coeff_zero_apply {l m : ℤ}
    (η : (J.relativeSymmetricPairingComplex g).X m) (hlm : l + 1 = m) {p q : ℤ}
    (hpq : p + q + (m + (0 : ℕ)) = 0) (x : K''.X p) (y : K''.X q) :
    (J.symmetricPairingCoeff K'' m 0).hom (((J.symmetricThomMap h).f m).hom η) p q ⟨hpq⟩ x y =
      (J.symmetricPairingCoeff K' m 0).hom
          ((homotopyCofiber.sndX (J.symmetricPairingComplexMap g) m).hom η) p q ⟨hpq⟩
          ((i.f p).hom x) ((i.f q).hom y) +
        (l + p).negOnePow • (J.symmetricPairingCoeff K l 0).hom
          ((homotopyCofiber.fstX (J.symmetricPairingComplexMap g) m l hlm).hom η) p (q + 1)
          ⟨by omega⟩ (((i ≫ g).f p).hom x) ((h.hom q (q + 1)).hom y) := by
  rw [J.symmetricThomMap_f h (show (down ℤ).Rel m l from hlm)]
  simp only [AddCommGrpCat.hom_add, _root_.add_apply, AddCommGrpCat.hom_comp,
    AddMonoidHom.comp_apply, map_add, pairingComplex_X_add_apply, LinearMap.add_apply]
  rw [h.symmetricPairingComplexMap_hom_coeff_zero_apply J hlm,
    symmetricPairingComplexMap_f_coeff_apply, HomologicalComplex.zero_f,
    ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero, add_comm]

/-- **The higher coherences of the algebraic Thom construction.** Let `η` be an element of the cone
of `Hom_R(K, DK)^{hC₂} ⟶ Hom_R(K', DK')^{hC₂}` with components `φ` and `ψ`. The coefficient in
position `s + 1` of its image is, for `x` of degree `p` and `y` of degree `q`,
`ψ_{s + 1}(i x, i y) + (-1)^(l + s + 1 + p) φ_{s + 1}(g i x, h y) +
(-1)^(l + p + (p + 1) (q + 1)) J (φ_s(h y, h x))`. -/
theorem symmetricThomMap_f_coeff_succ_apply {l m : ℤ}
    (η : (J.relativeSymmetricPairingComplex g).X m) (hlm : l + 1 = m) (s : ℕ) {p q : ℤ}
    (hpq : p + q + (m + (s + 1 : ℕ)) = 0) (x : K''.X p) (y : K''.X q) :
    (J.symmetricPairingCoeff K'' m (s + 1)).hom (((J.symmetricThomMap h).f m).hom η)
        p q ⟨hpq⟩ x y =
      (J.symmetricPairingCoeff K' m (s + 1)).hom
          ((homotopyCofiber.sndX (J.symmetricPairingComplexMap g) m).hom η) p q ⟨hpq⟩
          ((i.f p).hom x) ((i.f q).hom y) +
        (l + (s + 1 : ℕ) + p).negOnePow • (J.symmetricPairingCoeff K l (s + 1)).hom
          ((homotopyCofiber.fstX (J.symmetricPairingComplexMap g) m l hlm).hom η) p (q + 1)
          ⟨by omega⟩ (((i ≫ g).f p).hom x) ((h.hom q (q + 1)).hom y) +
        (l + p + (p + 1) * (q + 1)).negOnePow • J ((J.symmetricPairingCoeff K l s).hom
          ((homotopyCofiber.fstX (J.symmetricPairingComplexMap g) m l hlm).hom η) (q + 1) (p + 1)
          ⟨by push_cast at hpq; omega⟩ ((h.hom q (q + 1)).hom y) ((h.hom p (p + 1)).hom x)) := by
  rw [J.symmetricThomMap_f h (show (down ℤ).Rel m l from hlm)]
  simp only [AddCommGrpCat.hom_add, _root_.add_apply, AddCommGrpCat.hom_comp,
    AddMonoidHom.comp_apply, map_add, pairingComplex_X_add_apply, LinearMap.add_apply]
  rw [h.symmetricPairingComplexMap_hom_coeff_succ_apply J hlm,
    symmetricPairingComplexMap_f_coeff_apply, HomologicalComplex.zero_f,
    ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero]
  abel

/-- **The Wu class of an algebraic Thom construction on cycles on which the null-homotopy
vanishes.** Let `z` be a cycle of the cone of `Hom_R(K, DK)^{hC₂} ⟶ Hom_R(K', DK')^{hC₂}` with
component `ψ` in `Hom_R(K', DK')^{hC₂}`, and let `y` be a cycle of `K''` with `h y = 0`. Then the
element `ψ_n(i y, i y)` is symmetric, and the Wu class of the algebraic Thom construction of `[z]`
takes the value `[ψ_n(i y, i y)]` at `[y]`. -/
theorem wuClass_homologyMap_symmetricThomMap_homologyπ_homologyπ (n : ℕ) {m p : ℤ}
    (hm : (n : ℤ) = m) (hp : p + m = 0) (z : (J.relativeSymmetricPairingComplex g).cycles m)
    (y : K''.cycles p) (hy : (h.hom p (p + 1)).hom (K''.iCycles p y) = 0) :
    ∃ hψ : J ((J.symmetricPairingCoeff K' m n).hom
        ((homotopyCofiber.sndX (J.symmetricPairingComplexMap g) m).hom
          (((J.relativeSymmetricPairingComplex g).iCycles m).hom z)) p p ⟨by omega⟩
            ((i.f p).hom (K''.iCycles p y)) ((i.f p).hom (K''.iCycles p y))) =
      (J.symmetricPairingCoeff K' m n).hom
        ((homotopyCofiber.sndX (J.symmetricPairingComplexMap g) m).hom
          (((J.relativeSymmetricPairingComplex g).iCycles m).hom z)) p p ⟨by omega⟩
            ((i.f p).hom (K''.iCycles p y)) ((i.f p).hom (K''.iCycles p y)),
      J.wuClass K'' n hm hp ((homologyMap (J.symmetricThomMap h) m).hom
          (((J.relativeSymmetricPairingComplex g).homologyπ m).hom z)) (K''.homologyπ p y) =
        .mk J _ hψ := by
  have hz := apply_symmetricPairingCoeff_iCycles_self n hm hp
    ((cyclesMap (J.symmetricThomMap h) m).hom z) y
  rw [addCommGrpCat_homologyMap_homologyπ_apply, wuClass_homologyπ_homologyπ]
  suffices hψ : (J.symmetricPairingCoeff K'' m n).hom
      (((J.symmetricPairingComplex K'').iCycles m).hom
        ((cyclesMap (J.symmetricThomMap h) m).hom z)) p p ⟨by omega⟩ (K''.iCycles p y)
          (K''.iCycles p y) = (J.symmetricPairingCoeff K' m n).hom
      ((homotopyCofiber.sndX (J.symmetricPairingComplexMap g) m).hom
        (((J.relativeSymmetricPairingComplex g).iCycles m).hom z)) p p ⟨by omega⟩
          ((i.f p).hom (K''.iCycles p y)) ((i.f p).hom (K''.iCycles p y)) from
    ⟨hψ ▸ hz, by congr 1⟩
  rw [addCommGrpCat_iCycles_cyclesMap_apply]
  rcases n with _ | n
  · rw [symmetricThomMap_f_coeff_zero_apply h _ (sub_add_cancel m 1), hy, map_zero, smul_zero,
      add_zero]
  · rw [symmetricThomMap_f_coeff_succ_apply h _ (sub_add_cancel m 1), hy]
    simp

variable (n : ℕ) {l m p r : ℤ} (hm : ((n + 1 : ℕ) : ℤ) = m) (hp : p + m = 0) (hl : (n : ℤ) = l)
  (hr : r + l = 0)

/-- **The Wu class of an algebraic Thom construction and the Wu class of the boundary.**
Let `y` be a cycle of `K''` killed by `i`, so that `z = h y` is a cycle of `K`. Then the Wu class of
the algebraic Thom construction of `η` takes the same value at `[y]` as the Wu class of the boundary
of `η` at `[z]`. -/
theorem wuClass_homologyMap_symmetricThomMap_homologyπ_eq_wuClass_homologyδ
    (η : (J.relativeSymmetricPairingComplex g).homology m) (hlm : (down ℤ).Rel m l)
    (y : K''.cycles p) (z : K.cycles r) (hy : (i.f p).hom (K''.iCycles p y) = 0)
    (hz : K.iCycles r z = (h.hom p r).hom (K''.iCycles p y)) :
    J.wuClass K'' (n + 1) hm hp ((homologyMap (J.symmetricThomMap h) m).hom η)
        (K''.homologyπ p y) =
      J.wuClass K n hl hr
        ((homotopyCofiber.homologyδ (J.symmetricPairingComplexMap g) (fun j ↦ ⟨j + 1, rfl⟩)
          m l hlm).hom η)
        (K.homologyπ r z) := by
  obtain ⟨η, rfl⟩ := addCommGrpCat_homologyπ_surjective _ _ η
  -- The boundary of the class of `η` is the class of its component `φ` in `Hom_R(K, DK)^{hC₂}`.
  obtain ⟨φ, hδ, hφ⟩ : ∃ φ : (J.symmetricPairingComplex K).cycles l,
      (homotopyCofiber.homologyδ (J.symmetricPairingComplexMap g) (fun j ↦ ⟨j + 1, rfl⟩)
          m l hlm).hom
          (((J.relativeSymmetricPairingComplex g).homologyπ m).hom η) =
        ((J.symmetricPairingComplex K).homologyπ l).hom φ ∧
      ((J.symmetricPairingComplex K).iCycles l).hom φ =
        (homotopyCofiber.fstX (J.symmetricPairingComplexMap g) m l hlm).hom
          (((J.relativeSymmetricPairingComplex g).iCycles m).hom η) :=
    ⟨((J.symmetricPairingComplex K).liftCycles
        ((J.relativeSymmetricPairingComplex g).iCycles m ≫
          homotopyCofiber.fstX (J.symmetricPairingComplexMap g) m l hlm) _ rfl (by
            rw [Category.assoc, homotopyCofiber.iCycles_fstX_d])).hom η,
      congr(($(homotopyCofiber.homologyπ_homologyδ (J.symmetricPairingComplexMap g)
        (fun j ↦ ⟨j + 1, rfl⟩) m l hlm)).hom η),
      by rw [← AddCommGrpCat.comp_apply, liftCycles_i, AddCommGrpCat.comp_apply]⟩
  have hs := apply_symmetricPairingCoeff_iCycles_self n hl hr φ z
  obtain rfl : p + 1 = r := by omega
  rw [addCommGrpCat_homologyMap_homologyπ_apply, hδ, wuClass_homologyπ_homologyπ,
    wuClass_homologyπ_homologyπ, TateZero.mk_eq_mk_iff]
  -- As `i y = 0` and `h y = z`, only the last term of the coefficient remains.
  simp only [addCommGrpCat_iCycles_cyclesMap_apply,
    symmetricThomMap_f_coeff_succ_apply h _ (show l + 1 = m by simpa using hlm),
    HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, hy, map_zero,
    zero_apply, smul_zero, add_zero, zero_add]
  rw [← hz, ← hφ, hs]
  -- The value is now `± φ_n(z, z)`, which differs from `φ_n(z, z)` by a norm.
  generalize (J.symmetricPairingCoeff K l n).hom _ _ _ _ (K.iCycles _ z) (K.iCycles _ z) = v at hs ⊢
  rcases Int.units_eq_one_or (l + p + (p + 1) * (p + 1)).negOnePow with hε | hε
  · exact ⟨0, by simp [hε]⟩
  · exact ⟨-v, by simp only [hε, Units.neg_smul, one_smul, map_neg, hs]; abel⟩

end Wu

/-! ### The relative Wu class -/

section Relative

variable {C C' B B' : ChainComplex (ModuleCat.{v} R) ℤ}

/-- The null-homotopy of the composite `D(cone f) ⟶ DC' ⟶ DC` of the duals of the inclusion of `C'`
into the mapping cone of `f` and of `f`: the dual of the canonical null-homotopy of
`C ⟶ C' ⟶ cone f`. -/
def formDualCofiberHomotopy (f : C ⟶ C') :
    Homotopy (J.formDualComplexMap (homotopyCofiber.inr f) ≫ J.formDualComplexMap f) 0 :=
  (Homotopy.ofEq (formDualComplexMap_comp f (homotopyCofiber.inr f)).symm).trans <|
    ((homotopyCofiber.inrCompHomotopy f (fun j ↦ ⟨j + 1, rfl⟩)).formDualComplexMap J).trans
      (.ofEq (J.formDualComplexMap_zero C (homotopyCofiber f)))

/-- The null-homotopy `formDualCofiberHomotopy` restricts a functional of degree `p` on the mapping
cone of `f` to the summand `C`, up to the sign `(-1)^p`. -/
theorem formDualCofiberHomotopy_hom (f : C ⟶ C') {p q : ℤ} (hpq : p + 1 = q) :
    (J.formDualCofiberHomotopy f).hom p q = p.negOnePow • ModuleCat.ofHom
      (J.formDualMap (homotopyCofiber.inlX f (-q) (-p)
        (show (down ℤ).Rel (-p) (-q) by simp only [down_Rel]; omega)).hom) := by
  simp [formDualCofiberHomotopy, Homotopy.formDualComplexMap_hom,
    homotopyCofiber.inrCompHomotopy_hom f (fun j ↦ ⟨j + 1, rfl⟩) (-q) (-p)
      (show (down ℤ).Rel (-p) (-q) by simp only [down_Rel]; omega)]

/-- The **relative Wu class** `Hⁿ(f) → H_T⁰(C₂; M)` of a class in degree `n` of the relative complex
of symmetric structures of `Df : DC' ⟶ DC`, for a chain map `f : C ⟶ C'`: the Wu class of its
algebraic Thom construction, a symmetric structure on the mapping cone of `f`. Its source is
`Hⁿ(f) = H_(-n)(D(cone f))`. As for `wuClass`, the degrees are passed as integers `m` and `p` with
proofs of `n = m` and `p + m = 0`. -/
def relativeWuClass (f : C ⟶ C') (n : ℕ) {m p : ℤ} (hm : (n : ℤ) = m) (hp : p + m = 0) :
    (J.relativeSymmetricPairingComplex (J.formDualComplexMap f)).homology m →+
      ((J.formDualComplex (homotopyCofiber f)).homology p →ₗ[R] J.TateZero) :=
  (J.wuClass (J.formDualComplex (homotopyCofiber f)) n hm hp).comp
    (homologyMap (J.symmetricThomMap (J.formDualCofiberHomotopy f)) m).hom

variable {J} in
/-- The relative Wu class is the Wu class of the algebraic Thom construction. -/
theorem relativeWuClass_apply (f : C ⟶ C') (n : ℕ) {m p : ℤ} (hm : (n : ℤ) = m) (hp : p + m = 0)
    (η : (J.relativeSymmetricPairingComplex (J.formDualComplexMap f)).homology m) :
    J.relativeWuClass f n hm hp η = J.wuClass (J.formDualComplex (homotopyCofiber f)) n hm hp
      ((homologyMap (J.symmetricThomMap (J.formDualCofiberHomotopy f)) m).hom η) :=
  (rfl)

/-- The relative Wu class of the relative structure given by a symmetric structure `q` on `C'`, with
zero boundary, is the Wu class of `q` composed with the map `Hⁿ(f) → Hⁿ(C')`. -/
theorem relativeWuClass_homologyMap_inr (f : C ⟶ C') (n : ℕ) {m p : ℤ} (hm : (n : ℤ) = m)
    (hp : p + m = 0) (q : (J.symmetricPairingComplex (J.formDualComplex C')).homology m) :
    J.relativeWuClass f n hm hp ((homologyMap
        (homotopyCofiber.inr (J.symmetricPairingComplexMap (J.formDualComplexMap f))) m).hom q) =
      J.wuClass (J.formDualComplex C') n hm hp q ∘ₗ
        (homologyMap (J.formDualComplexMap (homotopyCofiber.inr f)) p).hom := by
  rw [relativeWuClass_apply, ← AddCommGrpCat.comp_apply, ← homologyMap_comp,
    inr_symmetricThomMap, wuClass_homologyMap_symmetricPairingComplexMap]

/-- **The relative Wu class on functionals on `C'`.** Let `u` be a cycle of `DC'` of degree `-n`
whose restriction to `C` vanishes. There is a class `y` in `Hⁿ(f)` such that for every relative
structure on `f`, given by a relative cycle with component `ψ` in the symmetric structures on `C'`,
the element `ψ_n(u, u)` is symmetric and the relative Wu class takes the value `[ψ_n(u, u)]` at
`y`. -/
theorem exists_relativeWuClass_homologyπ_eq (f : C ⟶ C') (n : ℕ) {m p : ℤ} (hm : (n : ℤ) = m)
    (hp : p + m = 0) (u : (J.formDualComplex C').X p)
    (hd : ((J.formDualComplex C').d p (p - 1)).hom u = 0)
    (hf : ((J.formDualComplexMap f).f p).hom u = 0) :
    ∃ y : (J.formDualComplex (homotopyCofiber f)).homology p,
      ∀ z : (J.relativeSymmetricPairingComplex (J.formDualComplexMap f)).cycles m,
        ∃ hψ : J ((J.symmetricPairingCoeff (J.formDualComplex C') m n).hom
            ((homotopyCofiber.sndX (J.symmetricPairingComplexMap (J.formDualComplexMap f)) m).hom
              (((J.relativeSymmetricPairingComplex (J.formDualComplexMap f)).iCycles m).hom z))
                p p ⟨by omega⟩ u u) =
          (J.symmetricPairingCoeff (J.formDualComplex C') m n).hom
            ((homotopyCofiber.sndX (J.symmetricPairingComplexMap (J.formDualComplexMap f)) m).hom
              (((J.relativeSymmetricPairingComplex (J.formDualComplexMap f)).iCycles m).hom z))
                p p ⟨by omega⟩ u u,
        J.relativeWuClass f n hm hp
          (((J.relativeSymmetricPairingComplex (J.formDualComplexMap f)).homologyπ m).hom z) y =
            .mk J _ hψ := by
  have hr : (down ℤ).Rel (-(p - 1)) (-p) := by simp only [down_Rel]; ring
  have hw : ((J.formDualComplex (homotopyCofiber f)).d p (p - 1)).hom
      (J.formDualMap (homotopyCofiber.sndX f (-p)).hom u) = 0 := by
    refine FormDual.ext (J := J) fun w ↦ ?_
    have hd' := congr($hd ((homotopyCofiber.sndX f (-(p - 1))).hom w))
    have hf' := congr($hf ((homotopyCofiber.fstX f (-(p - 1)) (-p) hr).hom w))
    rw [formDualComplex_d_apply, zero_apply, smul_eq_zero_iff_eq] at hd'
    rw [formDualComplexMap_f_apply, zero_apply] at hf'
    rw [formDualComplex_d_apply, formDualMap_apply, homotopyCofiber.d_sndX_apply f hr, map_add, hd',
      hf', add_zero, smul_zero, zero_apply]
  have hi : ((J.formDualComplexMap (homotopyCofiber.inr f)).f p).hom
      (J.formDualMap (homotopyCofiber.sndX f (-p)).hom u) = u :=
    FormDual.ext (J := J) fun w ↦ by
      rw [formDualComplexMap_f_apply, homotopyCofiber.inr_f, formDualMap_apply,
        homotopyCofiber.inrX_sndX_apply]
  let y := (J.formDualComplex (homotopyCofiber f)).moduleCatCyclesMk _ (p - 1) (by simp) hw
  have hy : ((J.formDualComplexMap (homotopyCofiber.inr f)).f p).hom
      ((J.formDualComplex (homotopyCofiber f)).iCycles p y) = u := by
    rw [iCycles_moduleCatCyclesMk, hi]
  refine ⟨(J.formDualComplex (homotopyCofiber f)).homologyπ p y, fun z ↦ ?_⟩
  have h := wuClass_homologyMap_symmetricThomMap_homologyπ_homologyπ
    (J.formDualCofiberHomotopy f) n hm hp z y <| by
      rw [iCycles_moduleCatCyclesMk, formDualCofiberHomotopy_hom J f rfl]
      refine FormDual.ext (J := J) fun w ↦ ?_
      simp [Units.smul_def, homotopyCofiber.inlX_sndX_apply]
  rw [relativeWuClass_apply]
  rwa [hy] at h

/-- **The relative Wu class determines the Wu class of the boundary.** For every class `x` in
`Hⁿ(C)` there is a class `y` in `Hⁿ⁺¹(f)`, independent of `η`, such that the relative Wu class of
every relative structure `η` on `f` takes the same value at `y` as the Wu class of the boundary of
`η` at `x`. -/
theorem exists_relativeWuClass_eq_wuClass_homologyδ (f : C ⟶ C') (n : ℕ) {l m p r : ℤ}
    (hm : ((n + 1 : ℕ) : ℤ) = m) (hp : p + m = 0) (hl : (n : ℤ) = l) (hr : r + l = 0)
    (hlm : (down ℤ).Rel m l) (x : (J.formDualComplex C).homology r) :
    ∃ y : (J.formDualComplex (homotopyCofiber f)).homology p,
      ∀ η : (J.relativeSymmetricPairingComplex (J.formDualComplexMap f)).homology m,
        J.relativeWuClass f (n + 1) hm hp η y =
          J.wuClass (J.formDualComplex C) n hl hr ((homotopyCofiber.homologyδ
            (J.symmetricPairingComplexMap (J.formDualComplexMap f)) (fun j ↦ ⟨j + 1, rfl⟩)
              m l hlm).hom η) x := by
  obtain ⟨z, rfl⟩ := (J.formDualComplex C).moduleCat_homologyπ_surjective _ x
  obtain rfl : p + 1 = r := by omega
  have hr' : (down ℤ).Rel (-p) (-(p + 1)) := by simp
  have h₁ : (down ℤ).Rel (-(p - 1)) (-p) := by simp only [down_Rel]; ring
  have hw : ((J.formDualComplex (homotopyCofiber f)).d p (p - 1)).hom (p.negOnePow •
      J.formDualMap (homotopyCofiber.fstX f (-p) (-(p + 1)) hr').hom
        ((J.formDualComplex C).iCycles (p + 1) z)) = 0 := by
    refine FormDual.ext (J := J) fun u ↦ ?_
    have hz := congr($((J.formDualComplex C).moduleCat_d_iCycles_apply (p + 1) p z)
      ((homotopyCofiber.fstX f (-(p - 1)) (-p) h₁).hom u))
    rw [formDualComplex_d_apply, zero_apply, smul_eq_zero_iff_eq] at hz
    rw [Units.smul_def, map_zsmul, _root_.smul_apply, formDualComplex_d_apply, formDualMap_apply,
      homotopyCofiber.d_fstX_apply f h₁ hr']
    simp [hz]
  refine ⟨(J.formDualComplex (homotopyCofiber f)).homologyπ p
    ((J.formDualComplex (homotopyCofiber f)).moduleCatCyclesMk _ (p - 1) (by simp) hw),
    fun η ↦ ?_⟩
  rw [relativeWuClass_apply]
  refine wuClass_homologyMap_symmetricThomMap_homologyπ_eq_wuClass_homologyδ _ n hm hp hl hr η hlm
    _ z ?_ ?_
  · rw [iCycles_moduleCatCyclesMk]
    refine FormDual.ext (J := J) fun u ↦ ?_
    rw [formDualComplexMap_f_apply, homotopyCofiber.inr_f]
    simp [Units.smul_def, homotopyCofiber.inrX_fstX_apply]
  · rw [iCycles_moduleCatCyclesMk, formDualCofiberHomotopy_hom J f rfl]
    refine FormDual.ext (J := J) fun u ↦ ?_
    simp [Units.smul_def, homotopyCofiber.inlX_fstX_apply, smul_smul]

/-- **The boundary of an even pair is even.** If the relative Wu class of a relative symmetric
structure on `f : C ⟶ C'` vanishes, then so does the Wu class of its boundary on `C`. -/
theorem wuClass_homologyδ_eq_zero_of_relativeWuClass_eq_zero (f : C ⟶ C') (n : ℕ) {l m p r : ℤ}
    (hm : ((n + 1 : ℕ) : ℤ) = m) (hp : p + m = 0) (hl : (n : ℤ) = l) (hr : r + l = 0)
    (hlm : (down ℤ).Rel m l)
    (η : (J.relativeSymmetricPairingComplex (J.formDualComplexMap f)).homology m)
    (hη : J.relativeWuClass f (n + 1) hm hp η = 0) :
    J.wuClass (J.formDualComplex C) n hl hr ((homotopyCofiber.homologyδ
      (J.symmetricPairingComplexMap (J.formDualComplexMap f)) (fun j ↦ ⟨j + 1, rfl⟩)
        m l hlm).hom η) = 0 := by
  ext x : 1
  obtain ⟨y, hy⟩ := J.exists_relativeWuClass_eq_wuClass_homologyδ f n hm hp hl hr hlm x
  rw [← hy, hη, LinearMap.zero_apply, LinearMap.zero_apply]

/-- **The Wu class of the boundary determines the relative Wu class on the kernel of
`Hⁿ⁺¹(f) → Hⁿ⁺¹(C')`.** For every class `y` in this kernel there is a class `x` in `Hⁿ(C)`,
independent of `η`, such that the Wu class of the boundary of every relative structure `η` on `f`
takes the same value at `x` as the relative Wu class of `η` at `y`. -/
theorem exists_wuClass_homologyδ_eq_relativeWuClass (f : C ⟶ C') (n : ℕ) {l m p r : ℤ}
    (hm : ((n + 1 : ℕ) : ℤ) = m) (hp : p + m = 0) (hl : (n : ℤ) = l) (hr : r + l = 0)
    (hlm : (down ℤ).Rel m l) (y : (J.formDualComplex (homotopyCofiber f)).homology p)
    (hy : (homologyMap (J.formDualComplexMap (homotopyCofiber.inr f)) p).hom y = 0) :
    ∃ x : (J.formDualComplex C).homology r,
      ∀ η : (J.relativeSymmetricPairingComplex (J.formDualComplexMap f)).homology m,
        J.wuClass (J.formDualComplex C) n hl hr ((homotopyCofiber.homologyδ
          (J.symmetricPairingComplexMap (J.formDualComplexMap f)) (fun j ↦ ⟨j + 1, rfl⟩)
            m l hlm).hom η) x = J.relativeWuClass f (n + 1) hm hp η y := by
  obtain ⟨y, rfl⟩ := (J.formDualComplex (homotopyCofiber f)).moduleCat_homologyπ_surjective _ y
  obtain rfl : p + 1 = r := by omega
  -- Functionals on `C'` extend to the mapping cone, so `y` can be corrected by a boundary to vanish
  -- on `C'`.
  obtain ⟨y', hy', hiy⟩ : ∃ y' : (J.formDualComplex (homotopyCofiber f)).cycles p,
      (J.formDualComplex (homotopyCofiber f)).homologyπ p y' =
          (J.formDualComplex (homotopyCofiber f)).homologyπ p y ∧
        ((J.formDualComplexMap (homotopyCofiber.inr f)).f p).hom
          ((J.formDualComplex (homotopyCofiber f)).iCycles p y') = 0 := by
    rw [moduleCat_homologyMap_homologyπ,
      moduleCat_homologyπ_eq_zero_iff_exists_d_eq _ ((down ℤ).prev_eq' rfl)] at hy
    obtain ⟨u, hu⟩ := hy
    obtain ⟨v, rfl⟩ : ∃ v, ((J.formDualComplexMap (homotopyCofiber.inr f)).f (p + 1)).hom v = u :=
      ⟨J.formDualMap (homotopyCofiber.sndX f (-(p + 1))).hom u, FormDual.ext (J := J) fun x ↦ by
        rw [formDualComplexMap_f_apply, homotopyCofiber.inr_f, formDualMap_apply,
          homotopyCofiber.inrX_sndX_apply]⟩
    refine ⟨y - (J.formDualComplex (homotopyCofiber f)).toCycles (p + 1) p v, ?_, ?_⟩
    · exact moduleCat_homologyπ_eq_of_iCycles_sub_eq_d _ (-v) (by
        rw [map_sub, moduleCat_iCycles_toCycles_apply, map_neg, sub_sub_cancel_left])
    · rw [map_sub, map_sub, moduleCat_iCycles_toCycles_apply, ← Hom.comm_apply, hu,
        moduleCat_iCycles_cyclesMap_apply, sub_self]
  -- The null-homotopy of `D(cone f) ⟶ DC' ⟶ DC` then sends `y'` to a cycle of `DC`.
  have hz : ((J.formDualComplex C).d (p + 1) p).hom
      (((J.formDualCofiberHomotopy f).hom p (p + 1)).hom
        ((J.formDualComplex (homotopyCofiber f)).iCycles p y')) = 0 := by
    have := congr($((J.formDualCofiberHomotopy f).iCycles_comp_hom_comp_d p).hom y')
    rw [(down ℤ).prev_eq' (show (down ℤ).Rel (p + 1) p from rfl)] at this
    simpa [hiy] using this
  refine ⟨(J.formDualComplex C).homologyπ (p + 1)
    ((J.formDualComplex C).moduleCatCyclesMk _ p (by simp) hz), fun η ↦ ?_⟩
  rw [← hy', relativeWuClass_apply]
  exact (wuClass_homologyMap_symmetricThomMap_homologyπ_eq_wuClass_homologyδ _ n hm hp hl hr η hlm
    y' _ hiy (iCycles_moduleCatCyclesMk ..)).symm

/-- **The converse for even pairs.** Suppose that `f : C ⟶ C'` induces an injective map
`Hⁿ⁺¹(C') → Hⁿ⁺¹(C)`, for instance because `Hⁿ⁺¹(C') = 0`. Then the relative Wu class of a relative
symmetric structure on `f` vanishes if and only if the Wu class of its boundary does. -/
theorem relativeWuClass_eq_zero_iff_wuClass_homologyδ_eq_zero (f : C ⟶ C') (n : ℕ) {l m p r : ℤ}
    (hm : ((n + 1 : ℕ) : ℤ) = m) (hp : p + m = 0) (hl : (n : ℤ) = l) (hr : r + l = 0)
    (hlm : (down ℤ).Rel m l) [Mono (homologyMap (J.formDualComplexMap f) p)]
    (η : (J.relativeSymmetricPairingComplex (J.formDualComplexMap f)).homology m) :
    J.relativeWuClass f (n + 1) hm hp η = 0 ↔
      J.wuClass (J.formDualComplex C) n hl hr ((homotopyCofiber.homologyδ
        (J.symmetricPairingComplexMap (J.formDualComplexMap f)) (fun j ↦ ⟨j + 1, rfl⟩)
          m l hlm).hom η) = 0 := by
  refine ⟨J.wuClass_homologyδ_eq_zero_of_relativeWuClass_eq_zero f n hm hp hl hr hlm η,
    fun hη ↦ LinearMap.ext fun y ↦ ?_⟩
  have h₀ : homologyMap (J.formDualComplexMap (homotopyCofiber.inr f)) p = 0 := by
    rw [← cancel_mono (homologyMap (J.formDualComplexMap f) p), ← homologyMap_comp, zero_comp,
      (J.formDualCofiberHomotopy f).homologyMap_eq, homologyMap_zero]
  obtain ⟨x, hx⟩ := J.exists_wuClass_homologyδ_eq_relativeWuClass f n hm hp hl hr hlm y
    (by simp [h₀])
  rw [← hx, hη, LinearMap.zero_apply, LinearMap.zero_apply]

/-! ### Naturality -/

variable {f : C ⟶ C'} {f₁ : B ⟶ B'}

/-- The map of relative complexes of symmetric structures induced by a map of pairs, that is, a
commutative square `α` from `f : C ⟶ C'` to `f₁ : B ⟶ B'`: the pullback of symmetric structures
along the duals of the two components of `α`. -/
def relativeSymmetricPairingComplexMap (α : Arrow.mk f ⟶ Arrow.mk f₁) :
    J.relativeSymmetricPairingComplex (J.formDualComplexMap f) ⟶
      J.relativeSymmetricPairingComplex (J.formDualComplexMap f₁) :=
  homotopyCofiber.mapArrowHom _ _ (fun j ↦ ⟨j + 1, rfl⟩)
    (Arrow.homMk (J.symmetricPairingComplexMap (J.formDualComplexMap α.left))
      (J.symmetricPairingComplexMap (J.formDualComplexMap α.right)) (by
        simp only [Arrow.mk_hom, ← symmetricPairingComplexMap_comp, ← formDualComplexMap_comp]
        exact congrArg _ (congrArg _ α.w)))

section

variable (α : Arrow.mk f ⟶ Arrow.mk f₁)

/-- On the symmetric structures on `C'`, the map of relative complexes induced by `α` is the
pullback along the dual of `C' ⟶ B'`. -/
@[reassoc (attr := simp)]
theorem inr_relativeSymmetricPairingComplexMap :
    homotopyCofiber.inr (J.symmetricPairingComplexMap (J.formDualComplexMap f)) ≫
        J.relativeSymmetricPairingComplexMap α =
      J.symmetricPairingComplexMap (J.formDualComplexMap α.right) ≫
        homotopyCofiber.inr (J.symmetricPairingComplexMap (J.formDualComplexMap f₁)) :=
  homotopyCofiber.inr_mapArrowHom _ _ _ _

/-- On the symmetric structures on `C'`, the map of relative complexes induced by `α` is the
pullback along the dual of `C' ⟶ B'`, in every degree. -/
@[reassoc (attr := simp)]
theorem inrX_relativeSymmetricPairingComplexMap_f (n : ℤ) :
    homotopyCofiber.inrX (J.symmetricPairingComplexMap (J.formDualComplexMap f)) n ≫
        (J.relativeSymmetricPairingComplexMap α).f n =
      (J.symmetricPairingComplexMap (J.formDualComplexMap α.right)).f n ≫
        homotopyCofiber.inrX (J.symmetricPairingComplexMap (J.formDualComplexMap f₁)) n :=
  homotopyCofiber.inrX_mapArrowHom_f _ _ _ _ _

/-- On the symmetric structures on `C`, the map of relative complexes induced by `α` is the
pullback along the dual of `C ⟶ B`. -/
@[reassoc (attr := simp)]
theorem inlX_relativeSymmetricPairingComplexMap_f {m n : ℤ} (hnm : (down ℤ).Rel n m) :
    homotopyCofiber.inlX (J.symmetricPairingComplexMap (J.formDualComplexMap f)) m n hnm ≫
        (J.relativeSymmetricPairingComplexMap α).f n =
      (J.symmetricPairingComplexMap (J.formDualComplexMap α.left)).f m ≫
        homotopyCofiber.inlX (J.symmetricPairingComplexMap (J.formDualComplexMap f₁)) m n hnm :=
  homotopyCofiber.inlX_mapArrowHom_f _ _ _ _ _ _ _

/-- The component on `B'` of the image under the map of relative complexes induced by `α`. -/
@[reassoc (attr := simp)]
theorem relativeSymmetricPairingComplexMap_f_sndX (n : ℤ) :
    (J.relativeSymmetricPairingComplexMap α).f n ≫
        homotopyCofiber.sndX (J.symmetricPairingComplexMap (J.formDualComplexMap f₁)) n =
      homotopyCofiber.sndX (J.symmetricPairingComplexMap (J.formDualComplexMap f)) n ≫
        (J.symmetricPairingComplexMap (J.formDualComplexMap α.right)).f n :=
  homotopyCofiber.mapArrowHom_f_sndX _ _ _ _ _

/-- The component on `B` of the image under the map of relative complexes induced by `α`. -/
@[reassoc (attr := simp)]
theorem relativeSymmetricPairingComplexMap_f_fstX {m n : ℤ} (hnm : (down ℤ).Rel n m) :
    (J.relativeSymmetricPairingComplexMap α).f n ≫
        homotopyCofiber.fstX (J.symmetricPairingComplexMap (J.formDualComplexMap f₁)) n m hnm =
      homotopyCofiber.fstX (J.symmetricPairingComplexMap (J.formDualComplexMap f)) n m hnm ≫
        (J.symmetricPairingComplexMap (J.formDualComplexMap α.left)).f m :=
  homotopyCofiber.mapArrowHom_f_fstX _ _ _ _ _ _ _

/-- **Naturality of the boundary.** The boundary of the image of a relative structure under the map
of relative complexes induced by `α` is the pullback of its boundary along the dual of `C ⟶ B`. -/
@[reassoc]
theorem homologyMap_relativeSymmetricPairingComplexMap_comp_homologyδ {l m : ℤ}
    (hlm : (down ℤ).Rel m l) :
    homologyMap (J.relativeSymmetricPairingComplexMap α) m ≫
        homotopyCofiber.homologyδ (J.symmetricPairingComplexMap (J.formDualComplexMap f₁))
          (fun j ↦ ⟨j + 1, rfl⟩) m l hlm =
      homotopyCofiber.homologyδ (J.symmetricPairingComplexMap (J.formDualComplexMap f))
          (fun j ↦ ⟨j + 1, rfl⟩) m l hlm ≫
        homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap α.left)) l :=
  homotopyCofiber.homologyMap_mapArrowHom_comp_homologyδ _ _ _ _ _ _ _

end

/-- **Homotopy invariance of the relative complex.** A map of pairs whose components are homotopy
equivalences induces a quasi-isomorphism of relative complexes of symmetric structures. -/
theorem quasiIso_relativeSymmetricPairingComplexMap (α : Arrow.mk f ⟶ Arrow.mk f₁)
    (hl : homotopyEquivalences _ _ α.left) (hr : homotopyEquivalences _ _ α.right) :
    QuasiIso (J.relativeSymmetricPairingComplexMap α) := by
  have h {K L : ChainComplex (ModuleCat.{v} R) ℤ} {φ : K ⟶ L} (hφ : homotopyEquivalences _ _ φ) :
      QuasiIso (J.symmetricPairingComplexMap (J.formDualComplexMap φ)) := by
    obtain ⟨e, rfl⟩ := hφ
    exact J.quasiIso_symmetricPairingComplexMap_formDualComplexMap e
  -- The map of relative complexes is defined as the map of mapping cones given by the square `β`.
  let β : Arrow.mk (J.symmetricPairingComplexMap (J.formDualComplexMap f)) ⟶
      Arrow.mk (J.symmetricPairingComplexMap (J.formDualComplexMap f₁)) :=
    Arrow.homMk (J.symmetricPairingComplexMap (J.formDualComplexMap α.left))
      (J.symmetricPairingComplexMap (J.formDualComplexMap α.right)) (by
        simp only [Arrow.mk_hom, ← symmetricPairingComplexMap_comp, ← formDualComplexMap_comp,
          Arrow.w_mk])
  have : QuasiIso β.left := h hl
  have : QuasiIso β.right := h hr
  exact homotopyCofiber.quasiIso_mapArrowHom _ _ _ β

variable (f) in
/-- The identity of a pair induces the identity of its relative complex. -/
@[simp]
theorem relativeSymmetricPairingComplexMap_id :
    J.relativeSymmetricPairingComplexMap (𝟙 (Arrow.mk f)) = 𝟙 _ := by
  ext n : 1
  refine homotopyCofiber.ext_from_X (J.symmetricPairingComplexMap (J.formDualComplexMap f))
    (n - 1) n (by simp) ?_ ?_ <;> simp

variable (f f₁) in
/-- The zero map of pairs induces the zero map of relative complexes. -/
@[simp]
theorem relativeSymmetricPairingComplexMap_zero :
    J.relativeSymmetricPairingComplexMap (0 : Arrow.mk f ⟶ Arrow.mk f₁) = 0 := by
  ext n : 1
  refine homotopyCofiber.ext_from_X (J.symmetricPairingComplexMap (J.formDualComplexMap f))
    (n - 1) n (by simp) ?_ ?_ <;> simp

/-- A composite of maps of pairs induces the composite of the maps of relative complexes. -/
@[reassoc]
theorem relativeSymmetricPairingComplexMap_comp {A A' : ChainComplex (ModuleCat.{v} R) ℤ}
    {f₂ : A ⟶ A'} (α : Arrow.mk f ⟶ Arrow.mk f₁) (β : Arrow.mk f₁ ⟶ Arrow.mk f₂) :
    J.relativeSymmetricPairingComplexMap (α ≫ β) =
      J.relativeSymmetricPairingComplexMap α ≫ J.relativeSymmetricPairingComplexMap β := by
  ext n : 1
  refine homotopyCofiber.ext_from_X (J.symmetricPairingComplexMap (J.formDualComplexMap f))
    (n - 1) n (by simp) ?_ ?_ <;>
    simp [symmetricPairingComplexMap_comp]

/-- **Naturality of the algebraic Thom construction** in the pair: a map of pairs acts on the
Thom constructions through the map it induces between the mapping cones. -/
theorem relativeSymmetricPairingComplexMap_comp_symmetricThomMap (α : Arrow.mk f ⟶ Arrow.mk f₁) :
    J.relativeSymmetricPairingComplexMap α ≫
        J.symmetricThomMap (J.formDualCofiberHomotopy f₁) =
      J.symmetricThomMap (J.formDualCofiberHomotopy f) ≫
        J.symmetricPairingComplexMap (J.formDualComplexMap
          (homotopyCofiber.mapArrowHom f f₁ (fun j ↦ ⟨j + 1, rfl⟩) α)) := by
  ext n : 1
  refine homotopyCofiber.ext_from_X (J.symmetricPairingComplexMap (J.formDualComplexMap f))
    (n - 1) n (by simp) ?_ ?_
  · rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      inlX_relativeSymmetricPairingComplexMap_f_assoc, inlX_symmetricThomMap_f,
      inlX_symmetricThomMap_f_assoc]
    refine (Homotopy.symmetricPairingComplexMap_hom_comp_f _ _ J ?_ (fun p ↦ ?_) _ _).symm
    · rw [Category.assoc, ← formDualComplexMap_comp, ← formDualComplexMap_comp,
        ← formDualComplexMap_comp, ← formDualComplexMap_comp]
      have hα : α.left ≫ f₁ = f ≫ α.right := α.w
      simp only [Category.assoc, homotopyCofiber.inr_mapArrowHom, reassoc_of% hα]
    · rw [formDualCofiberHomotopy_hom J f₁ rfl, formDualCofiberHomotopy_hom J f rfl]
      simp only [formDualComplexMap_f, Linear.units_smul_comp, Linear.comp_units_smul,
        ← ModuleCat.ofHom_comp, ← formDualMap_comp, ← ModuleCat.hom_comp,
        homotopyCofiber.inlX_mapArrowHom_f]
  · rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      inrX_relativeSymmetricPairingComplexMap_f_assoc, inrX_symmetricThomMap_f,
      inrX_symmetricThomMap_f_assoc]
    simp only [← HomologicalComplex.comp_f, ← symmetricPairingComplexMap_comp,
      ← formDualComplexMap_comp, homotopyCofiber.inr_mapArrowHom]

/-- **Naturality of the relative Wu class.** For a map of pairs `α` from `f` to `f₁`, the relative
Wu class of the image of `η` is the relative Wu class of `η` composed with the map
`Hⁿ(f₁) → Hⁿ(f)` induced by `α`. -/
theorem relativeWuClass_homologyMap_relativeSymmetricPairingComplexMap
    (α : Arrow.mk f ⟶ Arrow.mk f₁) (n : ℕ) {m p : ℤ}
    (hm : (n : ℤ) = m) (hp : p + m = 0)
    (η : (J.relativeSymmetricPairingComplex (J.formDualComplexMap f)).homology m) :
    J.relativeWuClass f₁ n hm hp
        ((homologyMap (J.relativeSymmetricPairingComplexMap α) m).hom η) =
      J.relativeWuClass f n hm hp η ∘ₗ
        (homologyMap (J.formDualComplexMap
          (homotopyCofiber.mapArrowHom f f₁ (fun j ↦ ⟨j + 1, rfl⟩) α)) p).hom := by
  rw [relativeWuClass_apply, relativeWuClass_apply,
    ← wuClass_homologyMap_symmetricPairingComplexMap, ← AddCommGrpCat.comp_apply,
    ← AddCommGrpCat.comp_apply, ← homologyMap_comp, ← homologyMap_comp,
    relativeSymmetricPairingComplexMap_comp_symmetricThomMap J α]

end Relative

/-! ### Orthogonal sums -/

section OrthogonalSum

variable {J} {C₁ C₁' C₂ C₂' : ChainComplex (ModuleCat.{v} R) ℤ} {f₁ : C₁ ⟶ C₁'} {f₂ : C₂ ⟶ C₂'}
  {m n : ℤ}

/-- The **orthogonal sum** of relative symmetric structures on `f₁` and `f₂`, a relative symmetric
structure on `f₁ ⊞ f₂`. -/
def relativeOrthogonalSum
    (η₁ : (J.relativeSymmetricPairingComplex (J.formDualComplexMap f₁)).homology m)
    (η₂ : (J.relativeSymmetricPairingComplex (J.formDualComplexMap f₂)).homology m) :
    (J.relativeSymmetricPairingComplex (J.formDualComplexMap (biprod.map f₁ f₂))).homology m :=
  (homologyMap (J.relativeSymmetricPairingComplexMap (Arrow.biprodInl f₁ f₂)) m).hom η₁ +
    (homologyMap (J.relativeSymmetricPairingComplexMap (Arrow.biprodInr f₁ f₂)) m).hom η₂

/-- The orthogonal sum of `η₁` and `η₂` is the sum of their images under the maps of relative
complexes induced by the inclusions of `f₁` and `f₂` into `f₁ ⊞ f₂`. -/
theorem relativeOrthogonalSum_def
    (η₁ : (J.relativeSymmetricPairingComplex (J.formDualComplexMap f₁)).homology m)
    (η₂ : (J.relativeSymmetricPairingComplex (J.formDualComplexMap f₂)).homology m) :
    relativeOrthogonalSum η₁ η₂ =
      (homologyMap (J.relativeSymmetricPairingComplexMap (Arrow.biprodInl f₁ f₂)) m).hom η₁ +
        (homologyMap (J.relativeSymmetricPairingComplexMap (Arrow.biprodInr f₁ f₂)) m).hom η₂ :=
  (rfl)

/-- The image of an orthogonal sum under the map of relative complexes induced by `α` is the sum of
the images of the two summands under the maps induced by the components of `α`. -/
theorem homologyMap_relativeSymmetricPairingComplexMap_relativeOrthogonalSum
    {B B' : ChainComplex (ModuleCat.{v} R) ℤ} {f : B ⟶ B'}
    (α : Arrow.mk (biprod.map f₁ f₂) ⟶ Arrow.mk f)
    (η₁ : (J.relativeSymmetricPairingComplex (J.formDualComplexMap f₁)).homology m)
    (η₂ : (J.relativeSymmetricPairingComplex (J.formDualComplexMap f₂)).homology m) :
    (homologyMap (J.relativeSymmetricPairingComplexMap α) m).hom (relativeOrthogonalSum η₁ η₂) =
      (homologyMap (J.relativeSymmetricPairingComplexMap (Arrow.biprodInl f₁ f₂ ≫ α)) m).hom η₁ +
        (homologyMap (J.relativeSymmetricPairingComplexMap
          (Arrow.biprodInr f₁ f₂ ≫ α)) m).hom η₂ := by
  simp only [relativeOrthogonalSum_def, map_add, relativeSymmetricPairingComplexMap_comp,
    homologyMap_comp, AddCommGrpCat.comp_apply]

/-- The boundary of an orthogonal sum is the orthogonal sum of the boundaries. -/
theorem homologyδ_relativeOrthogonalSum (hmn : (down ℤ).Rel m n)
    (η₁ : (J.relativeSymmetricPairingComplex (J.formDualComplexMap f₁)).homology m)
    (η₂ : (J.relativeSymmetricPairingComplex (J.formDualComplexMap f₂)).homology m) :
    (homotopyCofiber.homologyδ (J.symmetricPairingComplexMap (J.formDualComplexMap
        (biprod.map f₁ f₂))) (fun j ↦ ⟨j + 1, rfl⟩) m n hmn).hom (relativeOrthogonalSum η₁ η₂) =
      (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap biprod.inl)) n).hom
          ((homotopyCofiber.homologyδ (J.symmetricPairingComplexMap (J.formDualComplexMap f₁))
            (fun j ↦ ⟨j + 1, rfl⟩) m n hmn).hom η₁) +
        (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap biprod.inr)) n).hom
          ((homotopyCofiber.homologyδ (J.symmetricPairingComplexMap (J.formDualComplexMap f₂))
            (fun j ↦ ⟨j + 1, rfl⟩) m n hmn).hom η₂) := by
  rw [relativeOrthogonalSum_def, map_add]
  -- The components on the sources of `Arrow.biprodInl` and `Arrow.biprodInr` are `biprod.inl` and
  -- `biprod.inr` by definition.
  exact congrArg₂ (· + ·)
    congr($(J.homologyMap_relativeSymmetricPairingComplexMap_comp_homologyδ
      (Arrow.biprodInl f₁ f₂) hmn).hom η₁)
    congr($(J.homologyMap_relativeSymmetricPairingComplexMap_comp_homologyδ
      (Arrow.biprodInr f₁ f₂) hmn).hom η₂)

/-- **The relative Wu class of an orthogonal sum** of relative symmetric structures vanishes if and
only if those of both summands do. -/
theorem relativeWuClass_relativeOrthogonalSum_eq_zero_iff (k : ℕ) {p : ℤ} (hm : (k : ℤ) = m)
    (hp : p + m = 0)
    (η₁ : (J.relativeSymmetricPairingComplex (J.formDualComplexMap f₁)).homology m)
    (η₂ : (J.relativeSymmetricPairingComplex (J.formDualComplexMap f₂)).homology m) :
    J.relativeWuClass (biprod.map f₁ f₂) k hm hp (relativeOrthogonalSum η₁ η₂) = 0 ↔
      J.relativeWuClass f₁ k hm hp η₁ = 0 ∧ J.relativeWuClass f₂ k hm hp η₂ = 0 := by
  constructor
  · -- The projections of `f₁ ⊞ f₂` carry the orthogonal sum to its summands.
    intro h
    have h₁ := J.relativeWuClass_homologyMap_relativeSymmetricPairingComplexMap
      (Arrow.biprodFst f₁ f₂) k hm hp (relativeOrthogonalSum η₁ η₂)
    have h₂ := J.relativeWuClass_homologyMap_relativeSymmetricPairingComplexMap
      (Arrow.biprodSnd f₁ f₂) k hm hp (relativeOrthogonalSum η₁ η₂)
    have inl_fst : Arrow.biprodInl f₁ f₂ ≫ Arrow.biprodFst f₁ f₂ = 𝟙 _ :=
      (Arrow.biprodBicone f₁ f₂).inl_fst
    have inr_fst : Arrow.biprodInr f₁ f₂ ≫ Arrow.biprodFst f₁ f₂ = 0 :=
      (Arrow.biprodBicone f₁ f₂).inr_fst
    have inl_snd : Arrow.biprodInl f₁ f₂ ≫ Arrow.biprodSnd f₁ f₂ = 0 :=
      (Arrow.biprodBicone f₁ f₂).inl_snd
    have inr_snd : Arrow.biprodInr f₁ f₂ ≫ Arrow.biprodSnd f₁ f₂ = 𝟙 _ :=
      (Arrow.biprodBicone f₁ f₂).inr_snd
    rw [homologyMap_relativeSymmetricPairingComplexMap_relativeOrthogonalSum, h,
      LinearMap.zero_comp] at h₁ h₂
    exact ⟨by simpa [inl_fst, inr_fst] using h₁, by simpa [inl_snd, inr_snd] using h₂⟩
  · rintro ⟨h₁, h₂⟩
    rw [relativeOrthogonalSum_def, map_add,
      relativeWuClass_homologyMap_relativeSymmetricPairingComplexMap,
      relativeWuClass_homologyMap_relativeSymmetricPairingComplexMap, h₁, h₂,
      LinearMap.zero_comp, LinearMap.zero_comp, add_zero]

end OrthogonalSum

end TauCeti.ModuleWithInvolution
