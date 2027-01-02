/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.CategoryTheory.Endomorphism.Power.Basic

/-!
# Constructions on chain homotopies

Constructions of chain homotopies, including composition of homotopy-commutative squares,
transport and iteration of homotopies, and assembly of null-homotopies from components.

`Homotopy.compSquare` composes specified square homotopies by postcomposing the first
and precomposing the second, retaining their sum rather than choosing a new outer homotopy.

`Homotopy.compLeftRightOfEq` transports a chain homotopy by precomposition and postcomposition
along given factorizations of the endpoints.

`Homotopy.compInvComp` passes a homotopy to a factor: if `u`, followed by an isomorphism `w`,
factors up to homotopy as `s ≫ t`, then a homotopy from `u ≫ z` to `g` gives one from
`s ≫ (t ≫ w⁻¹ ≫ z)` to `g`.

`Homotopy.ofRetract` transports a null-homotopy of the identity along a retraction, so a retract
of a contractible complex is contractible.

`HomotopyEquiv.invNaturality` turns a homotopy-commutative square whose horizontal sides are the
forward maps of chain homotopy equivalences, `Homotopy (e₁.hom ≫ b) (a ≫ e₂.hom)`, into a square
of homotopy inverses commuting up to chain homotopy: `e₁.inv ≫ a` is homotopic to `b ≫ e₂.inv`.
This is how a natural chain homotopy equivalence, such as the inclusion of smooth singular chains
into singular chains, has a homotopy inverse which is natural up to chain homotopy.

`HomotopyEquiv.homologyMap_inv` says that the inverse of a chain homotopy equivalence induces on
homology the inverse of the map induced by its forward map, the inverse law of Mathlib's
`HomotopyEquiv.toHomologyIso` stated for the induced maps themselves.

`Homotopy.restrict` restricts a homotopy to subcomplexes: when its components, restricted to a
complex mapping into the source, lift through a degreewise monomorphism into the target, the lifts
form a homotopy between the restricted maps.

`Homotopy.descCokernel` descends a homotopy along a degreewise cokernel.  Let `p : L ⟶ M` exhibit
`M` in each degree as the cokernel of `u : K ⟶ L`, and let `p' : L' ⟶ M'` be any morphism of
complexes.  A chain homotopy between morphisms `L ⟶ L'` whose components send the image of `u`
into the kernel of `p'` then descends to a chain homotopy between the induced morphisms `M ⟶ M'`.
Only the source side is assumed to be a degreewise cokernel; on the target side the hypothesis is
the bare vanishing `u.f i ≫ HL.hom i j ≫ p'.f j = 0`, which is what the universal property needs.
This is the mechanism behind homotopy invariance of relative homology, where `M` is the relative
chain complex of a pair, that is, the degreewise cokernel of the chains of the subspace, and the
vanishing holds because the homotopy restricts to the subspace.

`Homotopy.idPow` iterates a chain homotopy from the identity of `K` to an endomorphism `s`: it
exhibits every power `sᵐ` as homotopic to the identity, through the explicit operator
`∑_{k < m} sᵏ ≫ h`.  Its components are needed, and not just the existence of some homotopy, when
`m` is allowed to vary from one summand of `K` to another, as in the proof that small singular
chains for an open cover include as a chain homotopy equivalence.

`Homotopy.mkChainComplex` builds a null-homotopy of a chain map between `ℕ`-indexed chain
complexes from its components `h n : P.X n ⟶ Q.X (n + 1)`, given all at once together with the
homotopy identities in degree zero and in positive degrees.  It is the non-inductive counterpart of
Mathlib's `Homotopy.mkInductive`, for the situation where the components are constructed by a
recursion of their own rather than one degree at a time from the previous two.

`Homotopy.mkCochainComplex` is its counterpart for `ℕ`-indexed cochain complexes: a null-homotopy
of `e : P ⟶ Q` from components `h n : P.X (n + 1) ⟶ Q.X n` and the homotopy identities in degree
zero and in positive degrees. It is the non-inductive counterpart of `Homotopy.mkCoinductive`.

`Homotopy.mkCochainComplexInt` is the counterpart for `ℤ`-indexed cochain complexes: a
null-homotopy of `e : P ⟶ Q` from components `h n : P.X (n + 1) ⟶ Q.X n` and the homotopy
identities `e.f (n + 1) = d ≫ h (n + 1) + h n ≫ d`, stated in every degree `n + 1` so that no
index is a difference.

`Homotopy.ofIsColimit` glues homotopies along a coproduct of complexes computed degreewise: two
maps out of the coproduct are homotopic as soon as their restrictions to every summand are.
Dually, `Homotopy.ofIsLimit` glues homotopies along a product of complexes computed degreewise.

`Homotopy.comm_apply_of_rel` is the homotopy identity of a homotopy between maps of complexes of
modules, evaluated on elements of a degree with a differential into it and one out of it.
`Homotopy.comm_zero_apply` and `Homotopy.comm_succ_apply` are the homotopy identities for
`ℕ`-indexed chain complexes.

`CochainComplex.nonempty_homotopy_mkHomToSingle_zero_iff` characterizes null-homotopic chain maps
from a cochain complex `K` to an object `A` placed in degree `i`: the map given by `φ : Kⁱ ⟶ A` is
null-homotopic if and only if `φ` factors through the differential `Kⁱ ⟶ Kⁱ⁺¹`. It is Mathlib's
criterion `CochainComplex.HomComplex.Cocycle.toSingleMk_mem_coboundaries_iff`, translated from
coboundaries to homotopies.
`HomologicalComplex.nonempty_homotopy_zero_iff_of_d_eq_zero` says that a chain map from a complex
with zero differential is null-homotopic if and only if its components factor through the
differential of the target, for every complex shape.
In particular, `CochainComplex.nonempty_homotopy_zero_iff_of_single` characterizes null-homotopic
chain maps from an object `X` placed in degree `p` to a cochain complex `K`: such a map is
null-homotopic if and only if its component `X ⟶ Kᵖ` factors through the differential `Kᵖ⁻¹ ⟶ Kᵖ`.
`CochainComplex.exists_homotopy_of_comp_d_eq` removes the top component of a chain map up to
homotopy, if that component lifts along the differential of the target.

`Homotopy.cyclesMap_sub_eq` expresses the difference of the maps on cycles induced by
homotopic maps as a factorization through a term of the target complex. In particular, these
maps agree after passing to a stable category that kills that term. Equivalently,
`Homotopy.iCycles_comp_hom_comp_d` says that on cycles the difference of homotopic maps is the
differential of the homotopy.

`Homotopy.acyclic` says that a contractible complex, one whose identity is null-homotopic, is
acyclic.

`Homotopy.f_eq_of_dFrom_eq_zero_of_dTo_eq_zero` says that homotopic maps agree in a degree `i`
where the differential out of the source and the differential into the target vanish.

`Homotopy.hom_comp_d` is the homotopy identity in a degree with a next and a previous degree, solved
for the homotopy followed by the differential. For a contraction,
`Homotopy.d_comp_hom_comp_d` gives the cancellation `d h d = d` in any pair of degrees.

`Homotopy.equivSubZero_apply_hom` computes the components of the homotopy from `f - g` to `0`
that Mathlib's `Homotopy.equivSubZero` builds from a homotopy from `f` to `g`.

`HomotopyEquiv.ofHomotopyRetract` transfers a homotopy equivalence `e : HomotopyEquiv K₁ L₁` to a
morphism `i₂ : K₂ ⟶ L₂` that is a retract up to homotopy of `e.hom`, with transferred inverse
`rL ≫ e.inv ≫ jK` and without assuming any homotopy on the composites `jK ≫ rK` or `jL ≫ rL`,
together with component equations for its inverse homotopies and the identity-retract check.

`HomotopyEquiv.homotopyInv` shows that two homotopy equivalences with homotopic forward maps
have homotopic inverses and induce the same isomorphism on homology
(`HomotopyEquiv.toHomologyIso_eq_of_homotopy`), and
`HomotopyEquiv.homologyMap_comp_toHomologyIso_inv` records the induced naturality of
`(e.toHomologyIso i).inv` on homology.

`HomotopyEquiv.ofKernel` splits off a contractible direct summand: the kernel of an idempotent
endomorphism `p` of a complex that is homotopic to zero is a deformation retract of the complex,
with retraction `𝟙 - p`. Cancelling a contractible disk from a complex is an instance.

`HomotopyEquiv.ofHomotopyId` shows that a degreewise split epimorphism `p : K ⟶ L` is a homotopy
equivalence when the identity of `K` is homotopic to an endomorphism `s` over `L` some power of
which, in each degree, vanishes on the kernel of `p`. The exponent may vary with the degree, so `K`
may be filtered by infinitely many pieces that `s` moves one step down. The inverse is a strict
section of `p` (`HomotopyEquiv.ofHomotopyId_inv_comp`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe w v u

namespace Homotopy

/-- The component of the difference of two homotopic maps in a preadditive category is the
sum of the composites with the outgoing and incoming differentials. -/
theorem sub_f_eq {C : Type u} [Category.{v} C] [Preadditive C]
    {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex C c}
    {f g : K ⟶ L} (h : Homotopy f g) (i : ι) :
    f.f i - g.f i = K.d i (c.next i) ≫ h.hom (c.next i) i +
      h.hom i (c.prev i) ≫ L.d (c.prev i) i := by
  rw [← HomologicalComplex.sub_f_apply, h.sub_eq_nullHomotopicMap]
  simp only [nullHomotopicMap, dNext, prevD, AddMonoidHom.mk'_apply]

section Squares

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type*} {c : ComplexShape ι}
  {K₁ L₁ K₂ L₂ K₃ L₃ : HomologicalComplex C c}
  {φ₁ : K₁ ⟶ L₁} {φ₂ : K₂ ⟶ L₂} {φ₃ : K₃ ⟶ L₃}
  {a : K₁ ⟶ K₂} {b : L₁ ⟶ L₂} {a' : K₂ ⟶ K₃} {b' : L₂ ⟶ L₃}

/-- Compose two specified homotopy-commutative squares. The homotopy is the sum of the
postcomposition of the first homotopy and the precomposition of the second. -/
def compSquare (H : Homotopy (φ₁ ≫ b) (a ≫ φ₂))
    (H' : Homotopy (φ₂ ≫ b') (a' ≫ φ₃)) :
    Homotopy (φ₁ ≫ (b ≫ b')) ((a ≫ a') ≫ φ₃) :=
  (Homotopy.ofEq (Category.assoc _ _ _).symm).trans
    ((H.compRight b').trans
      ((Homotopy.ofEq (Category.assoc _ _ _)).trans
        ((H'.compLeft a).trans (Homotopy.ofEq (Category.assoc _ _ _).symm))))

@[simp]
lemma compSquare_hom (H : Homotopy (φ₁ ≫ b) (a ≫ φ₂))
    (H' : Homotopy (φ₂ ≫ b') (a' ≫ φ₃)) (p q : ι) :
    (H.compSquare H').hom p q = H.hom p q ≫ b'.f q + a.f p ≫ H'.hom p q := by
  simp [compSquare]

/-- **Naturality up to chain homotopy of homotopy inverses.** If the forward maps of chain
homotopy equivalences `e₁` and `e₂` commute with `a` and `b` up to chain homotopy,
`Homotopy (e₁.hom ≫ b) (a ≫ e₂.hom)`, then `e₁.inv ≫ a` is homotopic to `b ≫ e₂.inv`. -/
def _root_.HomotopyEquiv.invNaturality (e₁ : HomotopyEquiv K₁ L₁) (e₂ : HomotopyEquiv K₂ L₂)
    (w : Homotopy (e₁.hom ≫ b) (a ≫ e₂.hom)) :
    Homotopy (e₁.inv ≫ a) (b ≫ e₂.inv) :=
  (e₂.homotopyHomInvId.compLeftId (e₁.inv ≫ a)).symm.trans <|
    (Homotopy.ofEq (by simp only [Category.assoc])).trans <|
      ((w.symm.compRight e₂.inv).compLeft e₁.inv).trans <|
        (Homotopy.ofEq (by simp only [Category.assoc])).trans <|
          e₁.homotopyInvHomId.compRightId (b ≫ e₂.inv)

end Squares

/-- Transport a chain homotopy `H : Homotopy f' g'` by precomposition with `u : K ⟶ K'` and
postcomposition with `v : L' ⟶ L`, rewriting the endpoints along `hf : f = u ≫ f' ≫ v` and
`hg : g = u ≫ g' ≫ v`. -/
@[no_expose]
def compLeftRightOfEq {C : Type u} [Category.{v} C] [Preadditive C]
    {ι : Type*} {c : ComplexShape ι}
    {K L K' L' : HomologicalComplex C c} {f g : K ⟶ L} {f' g' : K' ⟶ L'}
    (H : Homotopy f' g') (u : K ⟶ K') (v : L' ⟶ L)
    (hf : f = u ≫ f' ≫ v) (hg : g = u ≫ g' ≫ v) :
    Homotopy f g :=
  (Homotopy.ofEq hf).trans (((H.compRight v).compLeft u).trans (Homotopy.ofEq hg.symm))

/-- The components of `Homotopy.compLeftRightOfEq` are obtained by precomposing with `u` and
postcomposing with `v`. -/
@[simp]
lemma compLeftRightOfEq_hom {C : Type u} [Category.{v} C] [Preadditive C]
    {ι : Type*} {c : ComplexShape ι}
    {K L K' L' : HomologicalComplex C c} {f g : K ⟶ L} {f' g' : K' ⟶ L'}
    (H : Homotopy f' g') (u : K ⟶ K') (v : L' ⟶ L)
    (hf : f = u ≫ f' ≫ v) (hg : g = u ≫ g' ≫ v) (p q : ι) :
    (H.compLeftRightOfEq u v hf hg).hom p q = u.f p ≫ H.hom p q ≫ v.f q := by
  simp [compLeftRightOfEq]

/-- If `u ≫ w` is chain homotopic to `s ≫ t` with `w` an isomorphism, and `u ≫ z` is chain homotopic
to `g`, then `s ≫ (t ≫ w⁻¹ ≫ z)` is chain homotopic to `g`. For `g = r • 𝟙` this says that a
retraction of `u` up to a scalar gives one of the factor `s`. -/
@[no_expose]
def compInvComp {V : Type u} [Category.{v} V] [Preadditive V] {ι : Type*} {c : ComplexShape ι}
    {A B C D E : HomologicalComplex V c} {u : A ⟶ B} {w : B ⟶ D} [hw : IsIso w] {s : A ⟶ C}
    {t : C ⟶ D} (h : Homotopy (u ≫ w) (s ≫ t)) {z : B ⟶ E} {g : A ⟶ E}
    (hz : Homotopy (u ≫ z) g) :
    Homotopy (s ≫ t ≫ inv w ≫ z) g :=
  (Homotopy.ofEq (Category.assoc _ _ _).symm).trans <|
    (h.symm.compRight (inv w ≫ z)).trans <| (Homotopy.ofEq (by simp)).trans hz

/-- The components of `Homotopy.compInvComp` are those of the second homotopy minus those of the
first postcomposed with `w⁻¹ ≫ z`. -/
@[simp]
lemma compInvComp_hom {V : Type u} [Category.{v} V] [Preadditive V] {ι : Type*}
    {c : ComplexShape ι} {A B C D E : HomologicalComplex V c} {u : A ⟶ B} {w : B ⟶ D} [IsIso w]
    {s : A ⟶ C} {t : C ⟶ D} (h : Homotopy (u ≫ w) (s ≫ t)) {z : B ⟶ E} {g : A ⟶ E}
    (hz : Homotopy (u ≫ z) g) (p q : ι) :
    (h.compInvComp hz).hom p q = hz.hom p q - h.hom p q ≫ (inv w).f q ≫ z.f q := by
  simp [compInvComp, sub_eq_neg_add]

/-- **A retract of a contractible complex is contractible**: a null-homotopy of the identity of
`L` transports along a retraction `r : Retract K L` to one of the identity of `K`. -/
@[no_expose]
def ofRetract {C : Type u} [Category.{v} C] [Preadditive C]
    {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex C c}
    (r : Retract K L) (h : Homotopy (𝟙 L) 0) : Homotopy (𝟙 K) 0 :=
  h.compLeftRightOfEq r.i r.r (by simp) (by simp)

/-- The components of `Homotopy.ofRetract` are those of the given homotopy, conjugated by the
retraction. -/
@[simp]
lemma ofRetract_hom {C : Type u} [Category.{v} C] [Preadditive C]
    {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex C c}
    (r : Retract K L) (h : Homotopy (𝟙 L) 0) (p q : ι) :
    (ofRetract r h).hom p q = r.i.f p ≫ h.hom p q ≫ r.r.f q := by
  simp [ofRetract]

section HomologyMap

variable {C : Type u} [Category.{v} C] [Preadditive C] {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex C c}

/-- The inverse of a chain homotopy equivalence `e` induces on homology the inverse of the map
induced by `e.hom`. -/
theorem _root_.HomotopyEquiv.homologyMap_inv (e : HomotopyEquiv K L) (i : ι) [K.HasHomology i]
    [L.HasHomology i] :
    HomologicalComplex.homologyMap e.inv i = inv (HomologicalComplex.homologyMap e.hom i) :=
  IsIso.eq_inv_of_hom_inv_id (e.toHomologyIso i).hom_inv_id

end HomologyMap

section Restrict

variable {C : Type u} [Category.{v} C] [Preadditive C] {ι : Type*} {c : ComplexShape ι}
  {K L A B : HomologicalComplex C c} {f g : K ⟶ L} {f' g' : A ⟶ B}

/-- **The restriction of a homotopy to subcomplexes.** Let `h` be a homotopy between
`f g : K ⟶ L`, let `e : A ⟶ K` be a morphism and `m : B ⟶ L` a degreewise monomorphism, and let
`f' g' : A ⟶ B` lift `e ≫ f` and `e ≫ g` through `m`. If the components of `h` precomposed with
`e` lift through `m`, as `k i j : Aⁱ ⟶ Bʲ`, then these lifts form a homotopy between `f'` and
`g'`. -/
@[no_expose]
def restrict (h : Homotopy f g) (e : A ⟶ K) (m : B ⟶ L) [∀ i, Mono (m.f i)]
    (hf : f' ≫ m = e ≫ f) (hg : g' ≫ m = e ≫ g) (k : ∀ i j, A.X i ⟶ B.X j)
    (hk : ∀ i j, k i j ≫ m.f j = e.f i ≫ h.hom i j) : Homotopy f' g' where
  hom := k
  zero i j hij := by rw [← cancel_mono (m.f j), hk, h.zero i j hij, comp_zero, zero_comp]
  comm i := by
    have hk' : (fun i j ↦ k i j ≫ m.f j) = fun i j ↦ e.f i ≫ h.hom i j :=
      funext fun i ↦ funext fun j ↦ hk i j
    rw [← cancel_mono (m.f i), Preadditive.add_comp, Preadditive.add_comp,
      ← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, hf, hg, ← dNext_comp_right,
      ← prevD_comp_right, hk', dNext_comp_left, prevD_comp_left, HomologicalComplex.comp_f,
      HomologicalComplex.comp_f, ← Preadditive.comp_add, ← Preadditive.comp_add, ← h.comm i]

@[simp]
lemma restrict_hom (h : Homotopy f g) (e : A ⟶ K) (m : B ⟶ L) [∀ i, Mono (m.f i)]
    (hf : f' ≫ m = e ≫ f) (hg : g' ≫ m = e ≫ g) (k : ∀ i j, A.X i ⟶ B.X j)
    (hk : ∀ i j, k i j ≫ m.f j = e.f i ≫ h.hom i j) : (h.restrict e m hf hg k hk).hom = k :=
  (rfl)

end Restrict

/-- On cycles, the difference of homotopic maps is the boundary of the homotopy: the
differential of the image of a cycle under the homotopy is the difference of its images. -/
@[reassoc]
theorem iCycles_comp_hom_comp_d {C : Type u} [Category.{v} C] [Preadditive C]
    {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex C c} {f g : K ⟶ L}
    (h : Homotopy f g) (i : ι) [K.HasHomology i] :
    K.iCycles i ≫ h.hom i (c.prev i) ≫ L.d (c.prev i) i = K.iCycles i ≫ (f.f i - g.f i) := by
  rw [h.comm i]
  simp [dNext, prevD, Preadditive.comp_add, ← Category.assoc]

/-- On cycles, the difference of homotopic maps factors through the preceding target term.
This identity does not require exactness of either complex. -/
theorem cyclesMap_sub_eq {C : Type u} [Category.{v} C] [Preadditive C]
    {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex C c} {f g : K ⟶ L}
    (h : Homotopy f g) (i : ι) [K.HasHomology i] [L.HasHomology i] :
    HomologicalComplex.cyclesMap f i - HomologicalComplex.cyclesMap g i =
      K.iCycles i ≫ h.hom i (c.prev i) ≫ L.toCycles (c.prev i) i := by
  apply (cancel_mono (L.iCycles i)).mp
  simp only [Preadditive.sub_comp, HomologicalComplex.cyclesMap_i, Category.assoc,
    HomologicalComplex.toCycles_i, iCycles_comp_hom_comp_d, Preadditive.comp_sub]

/-- A contractible complex is acyclic. -/
lemma acyclic {C : Type u} [Category.{v} C] [Preadditive C]
    {ι : Type*} {c : ComplexShape ι} {K : HomologicalComplex C c} [∀ i, K.HasHomology i]
    (h : Homotopy (𝟙 K) 0) : K.Acyclic := fun i ↦ by
  rw [HomologicalComplex.exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  simpa only [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero] using
    h.homologyMap_eq i

/-- Homotopic maps agree in a degree `i` where the differential out of `Kⁱ` and the differential
into `Lⁱ` vanish. -/
lemma f_eq_of_dFrom_eq_zero_of_dTo_eq_zero {C : Type u} [Category.{v} C] [Preadditive C]
    {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex C c} {g₁ g₂ : K ⟶ L}
    (h : Homotopy g₁ g₂) {i : ι} (hK : K.dFrom i = 0) (hL : L.dTo i = 0) : g₁.f i = g₂.f i := by
  simpa [dNext_eq_dFrom_fromNext, prevD_eq_toPrev_dTo, hK, hL] using h.comm i

/-- The homotopy identity in a degree `i` with a next degree `i'` and a previous degree `k`, solved
for the homotopy followed by the differential. For a contraction, `f = 𝟙 K` and `g = 0`. -/
@[reassoc]
lemma hom_comp_d {C : Type u} [Category.{v} C] [Preadditive C]
    {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex C c} {f g : K ⟶ L}
    (h : Homotopy f g) {i' i k : ι} (hi : c.Rel i i') (hk : c.Rel k i) :
    h.hom i k ≫ L.d k i = f.f i - g.f i - K.d i i' ≫ h.hom i' i := by
  rw [h.comm i, dNext_eq _ hi, prevD_eq _ hk]
  abel

/-- A differential followed by a contracting homotopy and the same differential
is the original differential. -/
@[reassoc (attr := simp)]
lemma d_comp_hom_comp_d {C : Type u} [Category.{v} C] [Preadditive C]
    {ι : Type*} {c : ComplexShape ι} {K : HomologicalComplex C c}
    (h : Homotopy (𝟙 K) 0) (i j : ι) :
    K.d i j ≫ h.hom j i ≫ K.d i j = K.d i j := by
  by_cases hij : c.Rel i j
  · have e := congrArg (K.d i j ≫ ·) (h.comm j)
    rw [prevD_eq _ hij] at e
    simpa [dNext, Preadditive.comp_add, ← Category.assoc] using e.symm
  · simp [K.shape i j hij]

/-- The homotopy from `f - g` to `0` obtained from a homotopy from `f` to `g` has the same
components. -/
@[simp]
lemma equivSubZero_apply_hom {C : Type u} [Category.{v} C] [Preadditive C]
    {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex C c} {f g : K ⟶ L}
    (h : Homotopy f g) : (equivSubZero h).hom = h.hom :=
  (rfl)

variable {C : Type u} [Category.{v} C] [Preadditive C] {ι : Type*} {c : ComplexShape ι}
  {K L M L' M' : HomologicalComplex C c}
  {fL gL : L ⟶ L'} {fM gM : M ⟶ M'}
  (HL : Homotopy fL gL)
  (u : K ⟶ L) (p : L ⟶ M) (p' : L' ⟶ M')
  (hw : ∀ i, u.f i ≫ p.f i = 0)
  (hp : ∀ i, IsColimit (CokernelCofork.ofπ (p.f i) (hw i)))
  (hcomm : ∀ i j, u.f i ≫ HL.hom i j ≫ p'.f j = 0)

include hw hp hcomm

/-- The components of the chain homotopy that `Homotopy.descCokernel` obtains on the quotient
complex `M`. -/
@[no_expose]
def descCokernelHom (i j : ι) : M.X i ⟶ M'.X j :=
  (CokernelCofork.IsColimit.desc' (hp i) (HL.hom i j ≫ p'.f j) (hcomm i j)).val

@[reassoc (attr := simp)]
lemma π_descCokernelHom (i j : ι) :
    p.f i ≫ descCokernelHom HL u p p' hw hp hcomm i j = HL.hom i j ≫ p'.f j :=
  (CokernelCofork.IsColimit.desc' (hp i) (HL.hom i j ≫ p'.f j) (hcomm i j)).property

private lemma π_comp_dNext (i : ι) :
    p.f i ≫ dNext i (descCokernelHom HL u p p' hw hp hcomm) = dNext i HL.hom ≫ p'.f i := by
  rw [← dNext_comp_left, ← dNext_comp_right]
  exact congrArg (fun F ↦ dNext i F) (by funext a b; exact π_descCokernelHom ..)

private lemma π_comp_prevD (i : ι) :
    p.f i ≫ prevD i (descCokernelHom HL u p p' hw hp hcomm) = prevD i HL.hom ≫ p'.f i := by
  rw [← prevD_comp_left, ← prevD_comp_right]
  exact congrArg (fun F ↦ prevD i F) (by funext a b; exact π_descCokernelHom ..)

/-- A chain homotopy on the total complexes whose components kill the subcomplex after composing
with `p'` descends to a chain homotopy on the quotient complex `M`. -/
@[no_expose]
def descCokernel (hf : p ≫ fM = fL ≫ p') (hg : p ≫ gM = gL ≫ p') : Homotopy fM gM where
  hom := descCokernelHom HL u p p' hw hp hcomm
  zero i j hij := Cofork.IsColimit.hom_ext (hp i) (by simp [HL.zero i j hij])
  comm i := Cofork.IsColimit.hom_ext (hp i) (by
    simp only [Cofork.π_ofπ, Preadditive.comp_add, π_comp_dNext, π_comp_prevD,
      ← HomologicalComplex.comp_f p fM, ← HomologicalComplex.comp_f p gM, hf, hg,
      HomologicalComplex.comp_f]
    rw [← Preadditive.add_comp, ← Preadditive.add_comp, ← HL.comm i])

@[simp]
lemma descCokernel_hom (hf : p ≫ fM = fL ≫ p') (hg : p ≫ gM = gL ≫ p') :
    (descCokernel HL u p p' hw hp hcomm hf hg).hom = descCokernelHom HL u p p' hw hp hcomm := (rfl)

@[reassoc]
lemma π_descCokernel_hom (hf : p ≫ fM = fL ≫ p') (hg : p ≫ gM = gL ≫ p') (i j : ι) :
    p.f i ≫ (descCokernel HL u p p' hw hp hcomm hf hg).hom i j = HL.hom i j ≫ p'.f j :=
  π_descCokernelHom HL u p p' hw hp hcomm i j

end Homotopy

section Pow

variable {C : Type u} [Category.{v} C] {ι : Type*} {c : ComplexShape ι}

namespace Homotopy

variable [Preadditive C] {K : HomologicalComplex C c} {s : K ⟶ K}

/-- Iterating a chain homotopy from the identity.  If `h` is a chain homotopy from the identity of
`K` to a chain endomorphism `s`, then `h.idPow m` is a chain homotopy from the identity to the
`m`-th power of `s`, whose operator in bidegree `(i, j)` is `∑_{k < m} (sᵏ)ᵢ ≫ hᵢⱼ`. -/
@[no_expose]
def idPow (h : Homotopy (𝟙 K) s) (m : ℕ) : Homotopy (𝟙 K) (End.of s ^ m).asHom where
  hom i j := ∑ k ∈ Finset.range m, (End.of s ^ k).asHom.f i ≫ h.hom i j
  zero i j hij := by simp [h.zero i j hij]
  comm i := by
    have hdn : dNext i (fun a b ↦ ∑ k ∈ Finset.range m, (End.of s ^ k).asHom.f a ≫ h.hom a b) =
        ∑ k ∈ Finset.range m, (End.of s ^ k).asHom.f i ≫ dNext i h.hom := by
      simpa only [Finset.sum_fn, dNext_comp_left] using
        map_sum (dNext i) (fun k a b ↦ (End.of s ^ k).asHom.f a ≫ h.hom a b) (Finset.range m)
    have hpv : prevD i (fun a b ↦ ∑ k ∈ Finset.range m, (End.of s ^ k).asHom.f a ≫ h.hom a b) =
        ∑ k ∈ Finset.range m, (End.of s ^ k).asHom.f i ≫ prevD i h.hom := by
      simpa only [Finset.sum_fn, prevD_comp_left] using
        map_sum (prevD i) (fun k a b ↦ (End.of s ^ k).asHom.f a ≫ h.hom a b) (Finset.range m)
    have hstep : ∀ k ∈ Finset.range m, (End.of s ^ k).asHom.f i ≫ dNext i h.hom +
        (End.of s ^ k).asHom.f i ≫ prevD i h.hom =
        (End.of s ^ k).asHom.f i - (End.of s ^ (k + 1)).asHom.f i := fun k _ ↦ by
      have hsum : dNext i h.hom + prevD i h.hom = 𝟙 (K.X i) - s.f i := by
        have hc := h.comm i
        rw [HomologicalComplex.id_f] at hc
        rw [hc]
        abel
      rw [← Preadditive.comp_add, hsum, Preadditive.comp_sub, Category.comp_id,
        HomologicalComplex.pow_f_succ]
    rw [hdn, hpv, ← Finset.sum_add_distrib, Finset.sum_congr rfl hstep,
      Finset.sum_range_sub' (fun k ↦ (End.of s ^ k).asHom.f i) m, pow_zero, End.one_asHom,
      HomologicalComplex.id_f]
    abel

@[simp]
lemma idPow_hom (h : Homotopy (𝟙 K) s) (m : ℕ) (i j : ι) :
    (h.idPow m).hom i j = ∑ k ∈ Finset.range m, (End.of s ^ k).asHom.f i ≫ h.hom i j := (rfl)

end Homotopy

end Pow

section MkChainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] {P Q : ChainComplex C ℕ}

namespace Homotopy

/-- A null-homotopy of a chain map `e : P ⟶ Q` between `ℕ`-indexed chain complexes, from its
components `h n : P.X n ⟶ Q.X (n + 1)` and the homotopy identities `e.f 0 = h 0 ≫ d` and
`e.f (n + 1) = d ≫ h n + h (n + 1) ≫ d`. The components are given all at once; compare
`Homotopy.mkInductive`, which constructs them one degree at a time. -/
@[no_expose]
def mkChainComplex (e : P ⟶ Q) (h : ∀ n, P.X n ⟶ Q.X (n + 1)) (comm_zero : e.f 0 = h 0 ≫ Q.d 1 0)
    (comm_succ : ∀ n, e.f (n + 1) = P.d (n + 1) n ≫ h n + h (n + 1) ≫ Q.d (n + 2) (n + 1)) :
    Homotopy e 0 where
  hom i j := if hij : i + 1 = j then h i ≫ eqToHom (congrArg Q.X hij) else 0
  zero i j hij := dite_eq_right (by simpa [ComplexShape.down_Rel] using hij)
  comm i := by
    cases i with
    | zero =>
        rw [dNext_zero_chainComplex, prevD_chainComplex]
        simpa using comm_zero
    | succ i =>
        rw [dNext_succ_chainComplex, prevD_chainComplex]
        simpa using comm_succ i

@[simp]
lemma mkChainComplex_hom_succ (e : P ⟶ Q) (h : ∀ n, P.X n ⟶ Q.X (n + 1))
    (comm_zero : e.f 0 = h 0 ≫ Q.d 1 0)
    (comm_succ : ∀ n, e.f (n + 1) = P.d (n + 1) n ≫ h n + h (n + 1) ≫ Q.d (n + 2) (n + 1))
    (n : ℕ) : (mkChainComplex e h comm_zero comm_succ).hom n (n + 1) = h n := by
  simp [mkChainComplex]

end Homotopy

end MkChainComplex

section MkCochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] {P Q : CochainComplex C ℕ}

namespace Homotopy

/-- A null-homotopy of a map `e : P ⟶ Q` between `ℕ`-indexed cochain complexes, from its
components `h n : P.X (n + 1) ⟶ Q.X n` and the homotopy identities `e.f 0 = d ≫ h 0` and
`e.f (n + 1) = d ≫ h (n + 1) + h n ≫ d`. The components are given all at once, as in
`Homotopy.mkChainComplex`; compare `Homotopy.mkCoinductive`, which constructs them one degree at a
time. -/
@[no_expose]
def mkCochainComplex (e : P ⟶ Q) (h : ∀ n, P.X (n + 1) ⟶ Q.X n)
    (comm_zero : e.f 0 = P.d 0 1 ≫ h 0)
    (comm_succ : ∀ n, e.f (n + 1) = P.d (n + 1) (n + 2) ≫ h (n + 1) + h n ≫ Q.d n (n + 1)) :
    Homotopy e 0 where
  hom i j := if hij : j + 1 = i then eqToHom (congrArg P.X hij.symm) ≫ h j else 0
  zero i j hij := dite_eq_right (by simpa [ComplexShape.up_Rel] using hij)
  comm i := by
    cases i with
    | zero =>
        rw [dNext_cochainComplex, prevD_zero_cochainComplex]
        simpa using comm_zero
    | succ i =>
        rw [dNext_cochainComplex, prevD_succ_cochainComplex]
        simpa using comm_succ i

@[simp]
lemma mkCochainComplex_hom_succ (e : P ⟶ Q) (h : ∀ n, P.X (n + 1) ⟶ Q.X n)
    (comm_zero : e.f 0 = P.d 0 1 ≫ h 0)
    (comm_succ : ∀ n, e.f (n + 1) = P.d (n + 1) (n + 2) ≫ h (n + 1) + h n ≫ Q.d n (n + 1))
    (n : ℕ) : (mkCochainComplex e h comm_zero comm_succ).hom (n + 1) n = h n := by
  simp [mkCochainComplex]

end Homotopy

end MkCochainComplex

section MkCochainComplexInt

variable {C : Type u} [Category.{v} C] [Preadditive C] {P Q : CochainComplex C ℤ}

namespace Homotopy

/-- A null-homotopy of a map `e : P ⟶ Q` between `ℤ`-indexed cochain complexes, from its
components `h n : P.X (n + 1) ⟶ Q.X n` and the homotopy identities
`e.f (n + 1) = d ≫ h (n + 1) + h n ≫ d`. Every degree is written as `n + 1`, so that no index is
ever a difference. The components are given all at once, as in `Homotopy.mkChainComplex`. -/
@[no_expose]
def mkCochainComplexInt (e : P ⟶ Q) (h : ∀ n, P.X (n + 1) ⟶ Q.X n)
    (comm : ∀ n, e.f (n + 1) = P.d (n + 1) (n + 1 + 1) ≫ h (n + 1) + h n ≫ Q.d n (n + 1)) :
    Homotopy e 0 where
  hom i j := if hij : j + 1 = i then eqToHom (congrArg P.X hij.symm) ≫ h j else 0
  zero i j hij := dite_eq_right (by simpa [ComplexShape.up_Rel] using hij)
  comm i := by
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    rw [dNext_eq _ (ComplexShape.up_mk (n + 1) (n + 1 + 1) rfl),
      prevD_eq _ (ComplexShape.up_mk n (n + 1) rfl)]
    simpa using comm n

@[simp]
lemma mkCochainComplexInt_hom (e : P ⟶ Q) (h : ∀ n, P.X (n + 1) ⟶ Q.X n)
    (comm : ∀ n, e.f (n + 1) = P.d (n + 1) (n + 1 + 1) ≫ h (n + 1) + h n ≫ Q.d n (n + 1))
    (n : ℤ) : (mkCochainComplexInt e h comm).hom (n + 1) n = h n := by
  simp [mkCochainComplexInt]

end Homotopy

end MkCochainComplexInt

section OfIsColimit

variable {C : Type u} [Category.{v} C] [Preadditive C] {ι : Type*} {c : ComplexShape ι}
  {J : Type w} {K : Discrete J ⥤ HomologicalComplex C c} {s : Cocone K}

namespace Homotopy

/-- Homotopies glue along a coproduct of complexes which is computed degreewise: two maps out of
the coproduct are homotopic as soon as their restrictions to every summand are. -/
def ofIsColimit (hs : ∀ i, IsColimit ((HomologicalComplex.eval C c i).mapCocone s))
    {L : HomologicalComplex C c} {f g : s.pt ⟶ L}
    (h : ∀ j, Homotopy (s.ι.app j ≫ f) (s.ι.app j ≫ g)) : Homotopy f g :=
  let H (i i' : ι) : s.pt.X i ⟶ L.X i' :=
    (hs i).desc (Cocone.mk _ (Discrete.natTrans fun j ↦ (h j).hom i i'))
  have hH (j : Discrete J) : (fun i i' ↦ (s.ι.app j).f i ≫ H i i') = (h j).hom :=
    funext₂ fun i _ ↦ (hs i).fac _ j
  { hom := H
    zero i i' hii' := (hs i).hom_ext fun j ↦ by
      rw [comp_zero]
      exact ((hs i).fac _ j).trans ((h j).zero i i' hii')
    comm i := (hs i).hom_ext fun j ↦ by
      simp only [Functor.mapCocone_ι_app, HomologicalComplex.eval_map]
      rw [Preadditive.comp_add, Preadditive.comp_add, ← dNext_comp_left, ← prevD_comp_left,
        hH, ← HomologicalComplex.comp_f, (h j).comm i, HomologicalComplex.comp_f] }

@[simp]
lemma ofIsColimit_hom (hs : ∀ i, IsColimit ((HomologicalComplex.eval C c i).mapCocone s))
    {L : HomologicalComplex C c} {f g : s.pt ⟶ L}
    (h : ∀ j, Homotopy (s.ι.app j ≫ f) (s.ι.app j ≫ g)) (j : Discrete J) (i i' : ι) :
    (s.ι.app j).f i ≫ (ofIsColimit hs h).hom i i' = (h j).hom i i' :=
  (hs i).fac _ j

end Homotopy

end OfIsColimit

section OfIsLimit

variable {C : Type u} [Category.{v} C] [Preadditive C] {ι : Type*} {c : ComplexShape ι}
  {J : Type w} {K : Discrete J ⥤ HomologicalComplex C c} {s : Cone K}

namespace Homotopy

/-- Homotopies glue along a product of complexes which is computed degreewise: two maps into
the product are homotopic as soon as their components are. -/
def ofIsLimit (hs : ∀ i, IsLimit ((HomologicalComplex.eval C c i).mapCone s))
    {L : HomologicalComplex C c} {f g : L ⟶ s.pt}
    (h : ∀ j, Homotopy (f ≫ s.π.app j) (g ≫ s.π.app j)) : Homotopy f g :=
  let H (i i' : ι) : L.X i ⟶ s.pt.X i' :=
    (hs i').lift (Cone.mk _ (Discrete.natTrans fun j ↦ (h j).hom i i'))
  have hH (j : Discrete J) : (fun i i' ↦ H i i' ≫ (s.π.app j).f i') = (h j).hom :=
    funext₂ fun _ i' ↦ (hs i').fac _ j
  { hom := H
    zero i i' hii' := (hs i').hom_ext fun j ↦ by
      rw [zero_comp]
      exact ((hs i').fac _ j).trans ((h j).zero i i' hii')
    comm i := (hs i).hom_ext fun j ↦ by
      simp only [Functor.mapCone_π_app, HomologicalComplex.eval_map]
      rw [Preadditive.add_comp, Preadditive.add_comp, ← dNext_comp_right, ← prevD_comp_right,
        hH, ← HomologicalComplex.comp_f, (h j).comm i, HomologicalComplex.comp_f] }

@[simp]
lemma ofIsLimit_hom (hs : ∀ i, IsLimit ((HomologicalComplex.eval C c i).mapCone s))
    {L : HomologicalComplex C c} {f g : L ⟶ s.pt}
    (h : ∀ j, Homotopy (f ≫ s.π.app j) (g ≫ s.π.app j)) (j : Discrete J) (i i' : ι) :
    (ofIsLimit hs h).hom i i' ≫ (s.π.app j).f i' = (h j).hom i i' :=
  (hs i').fac _ j

end Homotopy

end OfIsLimit

section ModuleCat

variable {R : Type*} [Ring R]

namespace Homotopy

/-- The homotopy identity on elements, in a degree `i` with differentials `i ⟶ j` and `k ⟶ i`. -/
theorem comm_apply_of_rel {ι : Type*} {c : ComplexShape ι}
    {K L : HomologicalComplex (ModuleCat R) c} {f g : K ⟶ L} (h : Homotopy f g) {i j k : ι}
    (hij : c.Rel i j) (hki : c.Rel k i) (x : K.X i) :
    f.f i x = h.hom j i (K.d i j x) + L.d k i (h.hom i k x) + g.f i x := by
  rw [h.comm i, dNext_eq _ hij, prevD_eq _ hki]
  simp

variable {P Q : ChainComplex (ModuleCat R) ℕ} {e e' : P ⟶ Q}

/-- The homotopy identity in degree zero, on elements: the difference of the two maps is the
boundary of the homotopy. -/
theorem comm_zero_apply (h : Homotopy e e') (x : P.X 0) :
    e.f 0 x = Q.d 1 0 (h.hom 0 1 x) + e'.f 0 x := by
  have hc := h.comm 0
  rw [dNext_zero_chainComplex, prevD_chainComplex, zero_add] at hc
  simpa using congrArg (fun φ : P.X 0 ⟶ Q.X 0 ↦ φ x) hc

/-- The homotopy identity in positive degrees, on elements. -/
theorem comm_succ_apply (h : Homotopy e e') (n : ℕ) (x : P.X (n + 1)) :
    e.f (n + 1) x =
      h.hom n (n + 1) (P.d (n + 1) n x) + Q.d (n + 2) (n + 1) (h.hom (n + 1) (n + 2) x) +
        e'.f (n + 1) x :=
  h.comm_apply_of_rel (ComplexShape.down_mk _ _ rfl) (ComplexShape.down_mk _ _ rfl) x

/-- On a cycle, the difference of homotopic maps is the boundary of the homotopy. -/
theorem d_hom_apply_of_d_eq_zero (h : Homotopy e e') {n : ℕ} (x : P.X n)
    (hx : P.d n (n - 1) x = 0) :
    Q.d (n + 1) n (h.hom n (n + 1) x) = e.f n x - e'.f n x := by
  cases n with
  | zero =>
    exact eq_sub_iff_add_eq.mpr (h.comm_zero_apply x).symm
  | succ n =>
    have hx' : P.d (n + 1) n x = 0 := by simpa using hx
    have hc := h.comm_succ_apply n x
    rw [hx', map_zero, zero_add] at hc
    exact eq_sub_iff_add_eq.mpr hc.symm

end Homotopy

end ModuleCat

section ZeroDifferential

variable {C : Type u} [Category.{v} C] [Preadditive C] {ι : Type*} {c : ComplexShape ι}

/-- **Null-homotopic chain maps from a complex with zero differential**: such a chain map is
null-homotopic if and only if each of its components factors through the differential of the
target. -/
lemma HomologicalComplex.nonempty_homotopy_zero_iff_of_d_eq_zero {K L : HomologicalComplex C c}
    (hd : ∀ i j, K.d i j = 0) (f : K ⟶ L) :
    Nonempty (Homotopy f 0) ↔
      ∀ i, ∃ l : K.X i ⟶ L.X (c.prev i), l ≫ L.d (c.prev i) i = f.f i := by
  have hnext (i : ι) (g : ∀ i j, K.X i ⟶ L.X j) : dNext i g = 0 := by simp [dNext, hd]
  refine ⟨fun ⟨ho⟩ i ↦ ⟨ho.hom i (c.prev i), ?_⟩, fun hl ↦ ?_⟩
  · rw [ho.comm i, hnext, zero_add, zero_f, add_zero]
    by_cases hi : c.Rel (c.prev i) i
    · rw [prevD_eq _ hi]
    · rw [prevD_eq_zero _ _ hi, L.shape _ _ hi, comp_zero]
  · choose h hh using hl
    classical
    refine ⟨⟨fun i j ↦ if hij : c.Rel j i then h i ≫ (L.XIsoOfEq (c.prev_eq' hij)).hom else 0,
      fun i j hij ↦ dite_eq_right hij, fun i ↦ ?_⟩⟩
    by_cases hi : c.Rel (c.prev i) i
    · rw [hnext, prevD_eq _ hi, dite_eq_left hi]
      simp [hh]
    · rw [hnext, prevD_eq_zero _ _ hi, ← hh, L.shape _ _ hi]
      simp

end ZeroDifferential

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]

open HomComplex in
/-- **Removing the top component of a chain map.** Let `f : K ⟶ L` vanish in degrees `> n`. If its
component in degree `n` lifts to `s : Kⁿ ⟶ Lⁿ⁻¹` along the differential of `L`, then `f` is
homotopic to a chain map which vanishes in degrees `≥ n`. -/
theorem exists_homotopy_of_comp_d_eq {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ)
    (hf : ∀ i, n < i → f.f i = 0) (s : K.X n ⟶ L.X (n - 1)) (hs : s ≫ L.d (n - 1) n = f.f n) :
    ∃ g : K ⟶ L, Nonempty (Homotopy f g) ∧ ∀ i, n ≤ i → g.f i = 0 := by
  -- subtract the null-homotopic chain map defined by the cochain `s` in the single degree `n`
  let h (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel j i) : K.X i ⟶ L.X j :=
    (Cochain.single s (-1)).v i j (by simp at hij; lia)
  refine ⟨f - Homotopy.nullHomotopicMap' h, ⟨Homotopy.equivSubZero.symm
    ((Homotopy.ofEq (sub_sub_cancel _ _)).trans (Homotopy.nullHomotopy' h))⟩, fun i hi ↦ ?_⟩
  have h₁ : h (i + 1) i (by simp) = 0 := Cochain.single_v_eq_zero _ _ _ _ _ (by lia)
  rw [HomologicalComplex.sub_f_apply,
    Homotopy.nullHomotopicMap'_f (k₂ := i - 1) (k₀ := i + 1) (by simp) (by simp),
    h₁, comp_zero, zero_add]
  rcases hi.eq_or_lt with rfl | hi
  · rw [show h n (n - 1) (by simp) = s from Cochain.single_v .., hs, sub_self]
  · rw [show h i (i - 1) (by simp) = 0 from Cochain.single_v_eq_zero _ _ _ _ _ (by lia),
      zero_comp, hf i hi, sub_self]

variable [HasZeroObject C]

open HomComplex in
/-- **Null-homotopic chain maps to an object in one degree**: the chain map from `K` to `A`
placed in degree `i` given by `φ : Kⁱ ⟶ A` is null-homotopic if and only if `φ` factors through
the differential `Kⁱ ⟶ Kʲ`, where `j = i + 1`. -/
lemma nonempty_homotopy_mkHomToSingle_zero_iff (K : CochainComplex C ℤ) {i j : ℤ}
    (hij : i + 1 = j) {A : C} (φ : K.X i ⟶ A)
    (hφ : ∀ k, (ComplexShape.up ℤ).Rel k i → K.d k i ≫ φ = 0) :
    Nonempty (Homotopy (HomologicalComplex.mkHomToSingle φ hφ) 0) ↔
      ∃ g : K.X j ⟶ A, K.d i j ≫ g = φ := by
  have hφ' : K.d (i - 1) i ≫ φ = 0 := hφ _ (by simp)
  rw [← Cocycle.toSingleMk_mem_coboundaries_iff φ (add_zero i) (i - 1) (by lia) hφ' j hij,
    mem_coboundaries_iff _ (-1) (by simp)]
  -- The cocycle of `Cocycle.toSingleMk` is the zero-cochain of the chain map.
  have h : (Cocycle.toSingleMk φ (add_zero i) (i - 1) (by lia) hφ' : Cochain _ _ 0) =
      Cochain.ofHom (HomologicalComplex.mkHomToSingle φ hφ) :=
    (Cochain.toSingleEquiv (add_zero i)).injective (by
      simp [Cochain.toSingleEquiv, HomologicalComplex.mkHomToSingle_f])
  rw [h]
  exact ⟨fun ⟨ho⟩ ↦ ⟨Cochain.ofHomotopy ho, by simp [δ_ofHomotopy]⟩,
    fun ⟨z, hz⟩ ↦ ⟨(Cochain.equivHomotopy _ _).symm ⟨z, by simpa using hz.symm⟩⟩⟩

/-- **Null-homotopic chain maps from an object in one degree**: a chain map `χ` from `X` placed
in degree `p` to `K` is null-homotopic if and only if its component `X ⟶ K^p` factors through the
differential `K^q ⟶ K^p`, where `q + 1 = p`. -/
lemma nonempty_homotopy_zero_iff_of_single (K : CochainComplex C ℤ) {X : C} {p q : ℤ}
    (hqp : q + 1 = p) (χ : (singleFunctor C p).obj X ⟶ K) :
    Nonempty (Homotopy χ 0) ↔
      ∃ g : X ⟶ K.X q, g ≫ K.d q p =
        (HomologicalComplex.singleObjXSelf (.up ℤ) p X).inv ≫ χ.f p := by
  obtain rfl : (ComplexShape.up ℤ).prev p = q := (ComplexShape.up ℤ).prev_eq' hqp
  rw [HomologicalComplex.nonempty_homotopy_zero_iff_of_d_eq_zero (fun i j ↦ by simp)]
  refine ⟨fun h ↦ ?_, fun ⟨g, hg⟩ i ↦ ?_⟩
  · obtain ⟨l, hl⟩ := h p
    exact ⟨(HomologicalComplex.singleObjXSelf (.up ℤ) p X).inv ≫ l, by rw [Category.assoc, hl]⟩
  · obtain rfl | hi := eq_or_ne i p
    · exact ⟨(HomologicalComplex.singleObjXSelf (.up ℤ) i X).hom ≫ g, by simp [hg]⟩
    · exact ⟨0, (HomologicalComplex.isZero_single_obj_X (.up ℤ) p X i hi).eq_of_src _ _⟩

end CochainComplex

namespace HomotopyEquiv

variable {C : Type u} [Category.{v} C] [Preadditive C] {ι : Type*} {c : ComplexShape ι}

section Retract

variable {K₁ L₁ K₂ L₂ : HomologicalComplex C c}

/-- Transfer a homotopy equivalence `e : HomotopyEquiv K₁ L₁` to a morphism `i₂ : K₂ ⟶ L₂`
along maps `jK : K₁ ⟶ K₂`, `jL : L₁ ⟶ L₂`, `rK : K₂ ⟶ K₁`, and `rL : L₂ ⟶ L₁` exhibiting `i₂`
as a retract up to homotopy of `e.hom`: homotopy-commutative squares `jK ≫ i₂ ~ e.hom ≫ jL` and
`i₂ ≫ rL ~ rK ≫ e.hom`, together with homotopies `rK ≫ jK ~ 𝟙 K₂` and `rL ≫ jL ~ 𝟙 L₂`.
The transferred homotopy inverse is `rL ≫ e.inv ≫ jK`; no homotopies on `jK ≫ rK` or `jL ≫ rL`
are used. -/
@[no_expose]
def ofHomotopyRetract (e : HomotopyEquiv K₁ L₁) (i₂ : K₂ ⟶ L₂)
    {jK : K₁ ⟶ K₂} {jL : L₁ ⟶ L₂} {rK : K₂ ⟶ K₁} {rL : L₂ ⟶ L₁}
    (hK : Homotopy (rK ≫ jK) (𝟙 K₂)) (hL : Homotopy (rL ≫ jL) (𝟙 L₂))
    (hj : Homotopy (jK ≫ i₂) (e.hom ≫ jL)) (hr : Homotopy (i₂ ≫ rL) (rK ≫ e.hom)) :
    HomotopyEquiv K₂ L₂ where
  hom := i₂
  inv := rL ≫ e.inv ≫ jK
  homotopyHomInvId :=
    (Homotopy.ofEq (Category.assoc i₂ rL (e.inv ≫ jK)).symm).trans
      ((hr.compRight (e.inv ≫ jK)).trans
        ((Homotopy.ofEq (by simp only [Category.assoc])).trans
          (((e.homotopyHomInvId.compRightId jK).compLeft rK).trans hK)))
  homotopyInvHomId :=
    (Homotopy.ofEq (by simp only [Category.assoc])).trans
      (((hj.compLeft e.inv).compLeft rL).trans
        ((Homotopy.ofEq (by simp only [Category.assoc])).trans
          (((e.homotopyInvHomId.compRightId jL).compLeft rL).trans hL)))

/-- The forward morphism of `ofHomotopyRetract` is `i₂`. -/
@[simp]
lemma ofHomotopyRetract_hom (e : HomotopyEquiv K₁ L₁) (i₂ : K₂ ⟶ L₂)
    {jK : K₁ ⟶ K₂} {jL : L₁ ⟶ L₂} {rK : K₂ ⟶ K₁} {rL : L₂ ⟶ L₁}
    (hK : Homotopy (rK ≫ jK) (𝟙 K₂)) (hL : Homotopy (rL ≫ jL) (𝟙 L₂))
    (hj : Homotopy (jK ≫ i₂) (e.hom ≫ jL)) (hr : Homotopy (i₂ ≫ rL) (rK ≫ e.hom)) :
    (e.ofHomotopyRetract i₂ hK hL hj hr).hom = i₂ :=
  (rfl)

/-- The homotopy inverse of `ofHomotopyRetract` is `rL ≫ e.inv ≫ jK`. -/
@[simp]
lemma ofHomotopyRetract_inv (e : HomotopyEquiv K₁ L₁) (i₂ : K₂ ⟶ L₂)
    {jK : K₁ ⟶ K₂} {jL : L₁ ⟶ L₂} {rK : K₂ ⟶ K₁} {rL : L₂ ⟶ L₁}
    (hK : Homotopy (rK ≫ jK) (𝟙 K₂)) (hL : Homotopy (rL ≫ jL) (𝟙 L₂))
    (hj : Homotopy (jK ≫ i₂) (e.hom ≫ jL)) (hr : Homotopy (i₂ ≫ rL) (rK ≫ e.hom)) :
    (e.ofHomotopyRetract i₂ hK hL hj hr).inv = rL ≫ e.inv ≫ jK :=
  (rfl)

/-- Components of the `hom ≫ inv ~ 𝟙` homotopy of `ofHomotopyRetract`. -/
@[simp]
lemma ofHomotopyRetract_homotopyHomInvId_hom (e : HomotopyEquiv K₁ L₁) (i₂ : K₂ ⟶ L₂)
    {jK : K₁ ⟶ K₂} {jL : L₁ ⟶ L₂} {rK : K₂ ⟶ K₁} {rL : L₂ ⟶ L₁}
    (hK : Homotopy (rK ≫ jK) (𝟙 K₂)) (hL : Homotopy (rL ≫ jL) (𝟙 L₂))
    (hj : Homotopy (jK ≫ i₂) (e.hom ≫ jL)) (hr : Homotopy (i₂ ≫ rL) (rK ≫ e.hom))
    (p q : ι) :
    (e.ofHomotopyRetract i₂ hK hL hj hr).homotopyHomInvId.hom p q =
      hr.hom p q ≫ e.inv.f q ≫ jK.f q + rK.f p ≫ e.homotopyHomInvId.hom p q ≫ jK.f q +
        hK.hom p q := by
  simp [ofHomotopyRetract, add_assoc]

/-- Components of the `inv ≫ hom ~ 𝟙` homotopy of `ofHomotopyRetract`. -/
@[simp]
lemma ofHomotopyRetract_homotopyInvHomId_hom (e : HomotopyEquiv K₁ L₁) (i₂ : K₂ ⟶ L₂)
    {jK : K₁ ⟶ K₂} {jL : L₁ ⟶ L₂} {rK : K₂ ⟶ K₁} {rL : L₂ ⟶ L₁}
    (hK : Homotopy (rK ≫ jK) (𝟙 K₂)) (hL : Homotopy (rL ≫ jL) (𝟙 L₂))
    (hj : Homotopy (jK ≫ i₂) (e.hom ≫ jL)) (hr : Homotopy (i₂ ≫ rL) (rK ≫ e.hom))
    (p q : ι) :
    (e.ofHomotopyRetract i₂ hK hL hj hr).homotopyInvHomId.hom p q =
      rL.f p ≫ e.inv.f p ≫ hj.hom p q + rL.f p ≫ e.homotopyInvHomId.hom p q ≫ jL.f q +
        hL.hom p q := by
  simp [ofHomotopyRetract, add_assoc]

/-- Sanity checks for the identity retract on `e`: the transferred inverse and both inverse
homotopies (when the witness homotopies vanish) reduce to `e`. -/
example (e : HomotopyEquiv K₁ L₁)
    (hK : Homotopy (𝟙 K₁ ≫ 𝟙 K₁) (𝟙 K₁)) (hL : Homotopy (𝟙 L₁ ≫ 𝟙 L₁) (𝟙 L₁))
    (hj : Homotopy (𝟙 K₁ ≫ e.hom) (e.hom ≫ 𝟙 L₁))
    (hr : Homotopy (e.hom ≫ 𝟙 L₁) (𝟙 K₁ ≫ e.hom)) :
    (e.ofHomotopyRetract e.hom hK hL hj hr).inv = e.inv := by
  simp

example (e : HomotopyEquiv K₁ L₁)
    (hK : Homotopy (𝟙 K₁ ≫ 𝟙 K₁) (𝟙 K₁)) (hL : Homotopy (𝟙 L₁ ≫ 𝟙 L₁) (𝟙 L₁))
    (hj : Homotopy (𝟙 K₁ ≫ e.hom) (e.hom ≫ 𝟙 L₁))
    (hr : Homotopy (e.hom ≫ 𝟙 L₁) (𝟙 K₁ ≫ e.hom))
    (hhK : hK.hom = 0) (hhr : hr.hom = 0) (p q : ι) :
    (e.ofHomotopyRetract e.hom hK hL hj hr).homotopyHomInvId.hom p q =
      e.homotopyHomInvId.hom p q := by
  simp [hhK, hhr]

example (e : HomotopyEquiv K₁ L₁)
    (hK : Homotopy (𝟙 K₁ ≫ 𝟙 K₁) (𝟙 K₁)) (hL : Homotopy (𝟙 L₁ ≫ 𝟙 L₁) (𝟙 L₁))
    (hj : Homotopy (𝟙 K₁ ≫ e.hom) (e.hom ≫ 𝟙 L₁))
    (hr : Homotopy (e.hom ≫ 𝟙 L₁) (𝟙 K₁ ≫ e.hom))
    (hhL : hL.hom = 0) (hhj : hj.hom = 0) (p q : ι) :
    (e.ofHomotopyRetract e.hom hK hL hj hr).homotopyInvHomId.hom p q =
      e.homotopyInvHomId.hom p q := by
  simp [hhL, hhj]

end Retract

section InverseUniqueness

variable {K L K₁ L₁ K₂ L₂ : HomologicalComplex C c}

/-- **Uniqueness of homotopy inverses up to homotopy.** Two homotopy equivalences whose forward
maps are homotopic have homotopic inverse maps (`e₁.inv ~ e₁.inv ≫ e₂.hom ≫ e₂.inv ~
e₁.inv ≫ e₁.hom ≫ e₂.inv ~ e₂.inv`). -/
@[no_expose]
def homotopyInv (e₁ e₂ : HomotopyEquiv K L) (h : Homotopy e₁.hom e₂.hom) :
    Homotopy e₁.inv e₂.inv :=
  (Homotopy.ofEq (Category.comp_id e₁.inv).symm).trans <|
    (e₁.invNaturality e₂ (a := 𝟙 K) (b := 𝟙 L)
      ((Homotopy.ofEq (Category.comp_id e₁.hom)).trans
        (h.trans (Homotopy.ofEq (Category.id_comp e₂.hom).symm)))).trans <|
      Homotopy.ofEq (Category.id_comp e₂.inv)

/-- The forward morphism of `toHomologyIso` is `homologyMap e.hom`. -/
@[simp]
lemma toHomologyIso_hom (e : HomotopyEquiv K L) (i : ι) [K.HasHomology i] [L.HasHomology i] :
    (e.toHomologyIso i).hom = HomologicalComplex.homologyMap e.hom i :=
  (rfl)

/-- The inverse morphism of `toHomologyIso` is `homologyMap e.inv`. -/
@[simp]
lemma toHomologyIso_inv (e : HomotopyEquiv K L) (i : ι) [K.HasHomology i] [L.HasHomology i] :
    (e.toHomologyIso i).inv = HomologicalComplex.homologyMap e.inv i :=
  (rfl)

/-- Two homotopy equivalences whose forward maps are homotopic induce the same isomorphism on
homology. -/
lemma toHomologyIso_eq_of_homotopy {e₁ e₂ : HomotopyEquiv K L} (h : Homotopy e₁.hom e₂.hom)
    (i : ι) [K.HasHomology i] [L.HasHomology i] :
    e₁.toHomologyIso i = e₂.toHomologyIso i :=
  Iso.ext (h.homologyMap_eq i)

/-- **Naturality of the inverse homology isomorphism.** A homotopy-commutative square between the
forward maps of two homotopy equivalences commutes on homology with the inverses of
`toHomologyIso`. -/
@[reassoc]
lemma homologyMap_comp_toHomologyIso_inv (e₁ : HomotopyEquiv K₁ L₁) (e₂ : HomotopyEquiv K₂ L₂)
    {fK : K₁ ⟶ K₂} {fL : L₁ ⟶ L₂} (h : Homotopy (fK ≫ e₂.hom) (e₁.hom ≫ fL)) (i : ι)
    [K₁.HasHomology i] [L₁.HasHomology i] [K₂.HasHomology i] [L₂.HasHomology i] :
    HomologicalComplex.homologyMap fL i ≫ (e₂.toHomologyIso i).inv =
      (e₁.toHomologyIso i).inv ≫ HomologicalComplex.homologyMap fK i := by
  simpa only [toHomologyIso_inv, HomologicalComplex.homologyMap_comp] using
    ((e₁.invNaturality e₂ h.symm).homologyMap_eq i).symm

end InverseUniqueness

section OfKernel

variable {K : HomologicalComplex C c} (p : K ⟶ K) [HasKernel p]

/-- **The kernel of a null-homotopic idempotent is a deformation retract.** If an idempotent
endomorphism `p` of a complex `K` is homotopic to zero, the inclusion of its kernel is a homotopy
equivalence. Its homotopy inverse is the projection `𝟙 - p`
(`HomotopyEquiv.ofKernel_inv_comp_kernel_ι`), which retracts the inclusion on the nose
(`HomotopyEquiv.kernel_ι_comp_ofKernel_inv`). -/
@[no_expose]
def ofKernel (hp : p ≫ p = p) (h : Homotopy p 0) : HomotopyEquiv (kernel p) K where
  hom := kernel.ι p
  inv := kernel.lift p (𝟙 K - p) (by rw [Preadditive.sub_comp, Category.id_comp, hp, sub_self])
  homotopyHomInvId := Homotopy.ofEq ((cancel_mono (kernel.ι p)).1 (by simp))
  homotopyInvHomId := (Homotopy.ofEq (kernel.lift_ι _ _ _)).trans <| Homotopy.equivSubZero.symm <|
    (Homotopy.ofEq (by abel)).trans (Homotopy.equivSubZero h.symm)

variable {p}

@[simp]
lemma ofKernel_hom (hp : p ≫ p = p) (h : Homotopy p 0) : (ofKernel p hp h).hom = kernel.ι p :=
  (rfl)

/-- The inclusion of the kernel of a null-homotopic idempotent `p` followed by the projection
`𝟙 - p` is the identity of the kernel. -/
@[reassoc (attr := simp)]
lemma kernel_ι_comp_ofKernel_inv (hp : p ≫ p = p) (h : Homotopy p 0) :
    kernel.ι p ≫ (ofKernel p hp h).inv = 𝟙 _ :=
  (cancel_mono (kernel.ι p)).1 (by simp [ofKernel])

/-- The projection onto the kernel of a null-homotopic idempotent `p`, followed by the inclusion,
is the complementary idempotent `𝟙 - p`. -/
@[reassoc (attr := simp)]
lemma ofKernel_inv_comp_kernel_ι (hp : p ≫ p = p) (h : Homotopy p 0) :
    (ofKernel p hp h).inv ≫ kernel.ι p = 𝟙 K - p :=
  kernel.lift_ι _ _ _

end OfKernel

section OfHomotopyId

open HomologicalComplex

variable {K L : HomologicalComplex C c} {s : K ⟶ K} (p : K ⟶ L) (σ : ∀ i, L.X i ⟶ K.X i)

section Powers

variable {p σ}

/-- The powers of an endomorphism over `L` are endomorphisms over `L`. -/
private lemma pow_f_comp (hs : s ≫ p = p) (m : ℕ) (i : ι) :
    (End.of s ^ m).asHom.f i ≫ p.f i = p.f i := by
  rw [← comp_f, ← End.pow_asHom_comm_of_comp_eq (1 : End L) (End.of s) (by simpa using hs.symm),
    one_pow, End.one_asHom, Category.comp_id]

variable (hσ : ∀ i, σ i ≫ p.f i = 𝟙 _) (hs : s ≫ p = p) {N : ι → ℕ}
  (hN : ∀ i, p.f i ≫ σ i ≫ (End.of s ^ N i).asHom.f i = (End.of s ^ N i).asHom.f i)

include hN in
/-- A morphism killed by `p` is killed by the powers `sᵐ` with `m ≥ N i`. -/
private lemma comp_pow_f_eq_zero {A : C} {i : ι} {m : ℕ} (hm : N i ≤ m) (x : A ⟶ K.X i)
    (hx : x ≫ p.f i = 0) : x ≫ (End.of s ^ m).asHom.f i = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm, pow_add, End.mul_asHom, comp_f, ← hN i]
  simp [reassoc_of% hx]

include hs hN in
/-- The composites of `σ i` with the powers `sᵐ`, `m ≥ N i`, all agree. -/
private lemma section_comp_pow_f {i : ι} {m : ℕ} (hm : N i ≤ m) :
    σ i ≫ (End.of s ^ m).asHom.f i = σ i ≫ (End.of s ^ N i).asHom.f i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h := comp_pow_f_eq_zero hN le_rfl (σ i ≫ (End.of s ^ k).asHom.f i - σ i) (by
    rw [Preadditive.sub_comp, Category.assoc, pow_f_comp hs, sub_self])
  rw [pow_add, End.mul_asHom, comp_f, ← sub_eq_zero, ← h]
  simp

include hσ hN in
/-- The powers `sᵐ`, `m ≥ N i`, all agree with `p ≫ σ ≫ s ^ N i`. -/
private lemma comp_section_comp_pow_f (hs : s ≫ p = p) {i : ι} {m : ℕ} (hm : N i ≤ m) :
    p.f i ≫ σ i ≫ (End.of s ^ N i).asHom.f i = (End.of s ^ m).asHom.f i := by
  have h := comp_pow_f_eq_zero hN hm (p.f i ≫ σ i - 𝟙 _) (by simp [hσ])
  rwa [Preadditive.sub_comp, Category.assoc, Category.id_comp, sub_eq_zero,
    section_comp_pow_f hs hN hm] at h

end Powers

variable (hσ : ∀ i, σ i ≫ p.f i = 𝟙 _) (h : Homotopy (𝟙 K) s) (hs : s ≫ p = p) (N : ι → ℕ)
  (hN : ∀ i, p.f i ≫ σ i ≫ (End.of s ^ N i).asHom.f i = (End.of s ^ N i).asHom.f i)

/-- The homotopy inverse of `ofHomotopyId`: in degree `i` the section `σ i` followed by `s ^ N i`.
It commutes with the differentials although `σ` need not. -/
@[no_expose]
private def ofHomotopyIdInv : L ⟶ K where
  f i := σ i ≫ (End.of s ^ N i).asHom.f i
  comm' i j _ := by
    have hi := section_comp_pow_f hs hN (le_max_left (N i) (N j))
    have hj := section_comp_pow_f hs hN (le_max_right (N i) (N j))
    have h₀ := comp_pow_f_eq_zero hN (le_max_right (N i) (N j)) (σ i ≫ K.d i j - L.d i j ≫ σ j)
      (by
        rw [Preadditive.sub_comp, Category.assoc, Category.assoc, hσ, ← Hom.comm, reassoc_of% hσ,
          Category.comp_id, sub_self])
    rw [Preadditive.sub_comp, sub_eq_zero] at h₀
    rw [← hi, ← hj, Category.assoc, Hom.comm, ← Category.assoc, h₀, Category.assoc]

/-- The homotopy inverse is a section of `p`. -/
private lemma ofHomotopyIdInv_comp : ofHomotopyIdInv p σ hσ hs N hN ≫ p = 𝟙 L := by
  ext i
  simp [ofHomotopyIdInv, pow_f_comp hs, hσ]

/-- `p` followed by the homotopy inverse is the stable value of the powers of `s`. -/
private lemma comp_ofHomotopyIdInv_f {i : ι} {m : ℕ} (hm : N i ≤ m) :
    p.f i ≫ (ofHomotopyIdInv p σ hσ hs N hN).f i = (End.of s ^ m).asHom.f i :=
  comp_section_comp_pow_f hσ hN hs hm

/-- The sum `∑ₖ (sᵏ - s^∞)`, where `s^∞ = p ≫ ofHomotopyIdInv` is the stable value of the powers of
`s`. It is finite in each degree. -/
@[no_expose]
private def ofHomotopyIdSum : K ⟶ K where
  f i := ∑ k ∈ Finset.range (N i),
    ((End.of s ^ k).asHom.f i - p.f i ≫ (ofHomotopyIdInv p σ hσ hs N hN).f i)
  comm' i j _ := by
    have H (i : ι) {m : ℕ} (hm : N i ≤ m) : ∑ k ∈ Finset.range (N i),
        ((End.of s ^ k).asHom.f i - p.f i ≫ (ofHomotopyIdInv p σ hσ hs N hN).f i) =
        ∑ k ∈ Finset.range m,
          ((End.of s ^ k).asHom.f i - p.f i ≫ (ofHomotopyIdInv p σ hσ hs N hN).f i) :=
      Finset.sum_subset (Finset.range_mono hm) fun k _ hk ↦ by
        rw [comp_ofHomotopyIdInv_f p σ hσ hs N hN (not_lt.1 fun h ↦ hk (Finset.mem_range.2 h)),
          sub_self]
    rw [H i (le_max_left (N i) (N j)), H j (le_max_right (N i) (N j)), Preadditive.sum_comp,
      Preadditive.comp_sum]
    simp [Preadditive.sub_comp, Preadditive.comp_sub]

/-- Telescoping: `(∑ₖ (sᵏ - s^∞)) ≫ (1 - s) = 1 - s^∞`. -/
private lemma ofHomotopyIdSum_comp :
    ofHomotopyIdSum p σ hσ hs N hN ≫ (𝟙 K - s) = 𝟙 K - p ≫ ofHomotopyIdInv p σ hσ hs N hN := by
  ext i
  have h₁ : p.f i ≫ (ofHomotopyIdInv p σ hσ hs N hN).f i ≫ s.f i =
      p.f i ≫ (ofHomotopyIdInv p σ hσ hs N hN).f i := by
    rw [← Category.assoc, comp_ofHomotopyIdInv_f p σ hσ hs N hN le_rfl, ← pow_f_succ,
      ← comp_ofHomotopyIdInv_f p σ hσ hs N hN (Nat.le_succ _),
      ← comp_ofHomotopyIdInv_f p σ hσ hs N hN le_rfl]
  have h₂ (k : ℕ) : ((End.of s ^ k).asHom.f i -
      p.f i ≫ (ofHomotopyIdInv p σ hσ hs N hN).f i) ≫ (𝟙 K - s).f i =
        (End.of s ^ k).asHom.f i - (End.of s ^ (k + 1)).asHom.f i := by
    simp [Preadditive.sub_comp, Preadditive.comp_sub, h₁, pow_f_succ]
  rw [comp_f, ofHomotopyIdSum, Preadditive.sum_comp, Finset.sum_congr rfl fun k _ ↦ h₂ k,
    Finset.sum_range_sub', sub_f_apply, comp_f, comp_ofHomotopyIdInv_f p σ hσ hs N hN le_rfl]
  simp

/-- **A projection over which the identity deforms to a locally nilpotent map is a homotopy
equivalence.** Let `p : K ⟶ L` have a section `σ i` in each degree, not necessarily compatible with
the differentials, and let `s` be an endomorphism of `K` over `L` which is homotopic to the
identity. If in each degree some power of `s` vanishes on the kernel of `p`, then `p` is a homotopy
equivalence. The vanishing is stated as `p ≫ σ ≫ s ^ N = s ^ N`, since `1 - p ≫ σ` is the projection
onto the kernel. -/
@[no_expose]
def ofHomotopyId : HomotopyEquiv K L where
  hom := p
  inv := ofHomotopyIdInv p σ hσ hs N hN
  homotopyHomInvId := (Homotopy.equivSubZero.symm <|
    (Homotopy.ofEq (ofHomotopyIdSum_comp p σ hσ hs N hN).symm).trans <|
      ((Homotopy.equivSubZero h).compLeft _).trans (.ofEq comp_zero)).symm
  homotopyInvHomId := .ofEq (ofHomotopyIdInv_comp p σ hσ hs N hN)

@[simp]
lemma ofHomotopyId_hom : (ofHomotopyId p σ hσ h hs N hN).hom = p := (rfl)

/-- In degree `i`, the inverse of `ofHomotopyId` is the section `σ i` followed by `s ^ N i`. -/
lemma ofHomotopyId_inv_f (i : ι) :
    (ofHomotopyId p σ hσ h hs N hN).inv.f i = σ i ≫ (End.of s ^ N i).asHom.f i :=
  (rfl)

/-- The inverse of `ofHomotopyId` is a section of `p`, and not only up to homotopy. -/
@[reassoc (attr := simp)]
lemma ofHomotopyId_inv_comp : (ofHomotopyId p σ hσ h hs N hN).inv ≫ p = 𝟙 L :=
  ofHomotopyIdInv_comp p σ hσ hs N hN

end OfHomotopyId

end HomotopyEquiv
