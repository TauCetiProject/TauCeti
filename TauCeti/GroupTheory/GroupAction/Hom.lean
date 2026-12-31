/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.PUnit
public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import Mathlib.GroupTheory.GroupAction.Pointwise
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Action.Sum
import Mathlib.GroupTheory.GroupAction.Blocks
import TauCeti.Data.Fin.Mk
import TauCeti.GroupTheory.GroupAction.Quotient.Basic

/-!
# Elementary equivariant maps and the existence of equivariant maps

Two elementary equivariant maps which `Mathlib/GroupTheory/GroupAction/Hom.lean` leaves
unrecorded: the unique equivariant map to the one-point space `PUnit`, and the constant equivariant
map whose value is a fixed point. The range of an equivariant map is an invariant subset of the
target. Equivariant maps along equal maps of scalars are equivalent (`MulActionHom.ofEqEquiv`).
For a group action, translation by `g` is equivariant along conjugation by `g`
(`MulActionHom.conjSMul`). A map equivariant along a homomorphism `σ` of groups sends the
stabilizer of a point into the preimage under `σ` of the stabilizer of its image, so `σ` restricts
to a homomorphism of stabilizers (`MulActionHom.stabilizerMap`).

For group actions, the stabilizer of the preimage of a set of values of an equivariant map is the
stabilizer of the set; in particular the stabilizer of the image of a point is the stabilizer of
the fibre through that point. An injective equivariant map preserves and reflects the orbit
relation. An injective map, equivariant at a point, preserves its stabilizer and, already for
monoid actions, whether it is fixed; no `MulActionHom` structure is needed. Injectivity on a set
containing the orbit of the point is enough for the stabilizer. If such a map is equivariant along a
homomorphism of the acting groups, the stabilizer of the point is the preimage of the stabilizer of
its image; if the homomorphism is surjective, the stabilizer of the image is the image of the
stabilizer.

An equivariant map `X →[G] Y` sends each point to a point whose stabilizer contains the
stabilizer of the first. Conversely, if every point of `X` has such a point in `Y`, an equivariant
map exists: choose a representative of each orbit of `X`, send it to a point of `Y` fixed by its
stabilizer, and extend along the orbit. More generally, an equivariant map `f : X →[G] Z` lifts
along an equivariant map `π : Y →[G] Z` exactly when every point `x` of `X` has a point over `f x`
whose stabilizer contains the stabilizer of `x`; the existence of an equivariant map `X →[G] Y` is
the case where `Z` is the point.

Evaluation at orbit representatives classifies equivariant maps by the fixed points of their
stabilizers (`MulActionHom.equivPiFixedPoints`). Its inverse extends each prescribed value
equivariantly along its orbit.

Two points have the same stabilizer exactly when an equivariant permutation of the whole space
carries one to the other: `g • a ↦ g • b` is then a bijection between the two orbits, which is
extended by its inverse on the orbit of `b` when the orbits differ, and by the identity elsewhere.

When `G` acts on `Y` through `G ⧸ U`, the equivariant functions from `X` to `Y` are as many as the
equivariant functions on the `G ⧸ U`-set of `U`-orbits of `X`.

## Main declarations

* `MulActionHom.toPUnit`: the equivariant map from any space to the point.
* `MulActionHom.constOfMemFixedPoints`: the constant equivariant map at a fixed point.
* `MulActionHom.range`: the range of an equivariant map, as an invariant subset.
* `MulActionHom.ofEqEquiv`: equivariant maps along equal maps of scalars, as an equivalence.
* `MulActionHom.conjSMul`: translation by `g`, equivariant along conjugation by `g`.
* `MulActionHom.stabilizerMap`: the homomorphism of stabilizers induced by a map equivariant along
  a homomorphism of groups.
* `TauCeti.MulAction.stabilizer_preimage_of_subset_range`: the stabilizer of the preimage of a set
  of values is the stabilizer of the set.
* `TauCeti.MulAction.stabilizer_eq_of_injective`, `TauCeti.MulAction.stabilizer_eq_of_injOn`,
  `TauCeti.MulAction.image_fixedPoints_of_bijective`: an equivariant map injective on an orbit
  preserves stabilizers, and a bijective one carries the fixed points onto the fixed points.
* `TauCeti.MulAction.comap_stabilizer_eq_of_injOn`, `TauCeti.MulAction.stabilizer_eq_map_of_injOn`:
  for a map that is injective on an orbit and equivariant along a homomorphism `φ` of groups, the
  stabilizer upstairs is the preimage under `φ` of the one downstairs; if `φ` is surjective, the one
  downstairs is the image of the one upstairs.
* `TauCeti.MulAction.orbitRel_apply_iff_of_injective`: an injective equivariant map preserves and
  reflects the orbit relation.
* `MulActionHom.stabilizer_le_of_apply_eq`: an equivariant map sends a point to a point whose
  stabilizer contains the stabilizer of the first.
* `MulActionHom.exists_comp_eq_iff`: an equivariant map lifts along an equivariant map exactly
  when every stabilizer of `X` is contained in the stabilizer of a point over the image.
* `TauCeti.MulAction.nonempty_mulActionHom_iff`: an equivariant map exists exactly when every
  stabilizer of `X` is contained in a stabilizer of `Y`.
* `MulActionHom.equivPiFixedPoints`: equivariant maps as stabilizer-fixed values at orbit
  representatives.
* `Equiv.Perm.viaEmbedding_smul`: an equivariant permutation, extended along an equivariant
  embedding, is equivariant.
* `TauCeti.MulAction.orbitEquivOfStabilizerEq`: for points `a` and `b` with the same stabilizer,
  the equivariant bijection `g • a ↦ g • b` between their orbits.
* `TauCeti.MulAction.exists_perm_map_smul_apply_eq_iff`: an equivariant permutation carries `a` to
  `b` exactly when `a` and `b` have the same stabilizer.
* `TauCeti.MulAction.equivariantEquivOfOrbits`,
  `TauCeti.MulAction.natCard_equivariant_eq_of_orbits`: equivariant functions on `X` are the
  pullbacks of those on its `U`-orbits.
-/

public section

open MulAction

universe w

namespace MulActionHom

variable {M N X Y : Type*} [SMul M X] {φ : M → N}

variable (X φ) in
/-- The equivariant map from `X` to the point. -/
def toPUnit : X →ₑ[φ] PUnit.{w + 1} :=
  ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl⟩

variable (X φ) in
theorem coe_toPUnit : ⇑(toPUnit.{w} X φ) = Function.const X PUnit.unit :=
  (rfl)

variable [Monoid N] [MulAction N Y]

/-- The equivariant map from `X` with constant value a fixed point `y` of `Y`. -/
def constOfMemFixedPoints {y : Y} (hy : y ∈ fixedPoints N Y) : X →ₑ[φ] Y :=
  ⟨fun _ ↦ y, fun m _ ↦ (hy (φ m)).symm⟩

@[simp]
theorem constOfMemFixedPoints_apply {y : Y} (hy : y ∈ fixedPoints N Y) (x : X) :
    constOfMemFixedPoints (φ := φ) hy x = y :=
  (rfl)

theorem coe_constOfMemFixedPoints {y : Y} (hy : y ∈ fixedPoints N Y) :
    ⇑(constOfMemFixedPoints (X := X) (φ := φ) hy) = Function.const X y :=
  (rfl)

section Range

variable {G : Type*} [SMul G X] [SMul G Y] (f : X →[G] Y)

/-- The range of an equivariant map, as an invariant subset of the target. -/
def range : SubMulAction G Y where
  carrier := Set.range f
  smul_mem' g := by
    rintro _ ⟨x, rfl⟩
    exact ⟨g • x, map_smul f g x⟩

@[simp]
theorem coe_range : (f.range : Set Y) = Set.range f :=
  Set.ext fun _ => Iff.rfl

@[simp]
theorem mem_range {y : Y} : y ∈ f.range ↔ ∃ x, f x = y :=
  Iff.rfl

end Range

end MulActionHom

namespace MulActionHom

variable {M N X Y : Type*} [SMul M X] [SMul N Y] {φ φ' : M → N}

/-- Equivariant maps along equal maps of scalars are the same: Mathlib's `MulActionHom.ofEq` as an
equivalence. -/
def ofEqEquiv (h : φ = φ') : (X →ₑ[φ] Y) ≃ (X →ₑ[φ'] Y) where
  toFun := ofEq h
  invFun := ofEq h.symm
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem ofEqEquiv_apply (h : φ = φ') (f : X →ₑ[φ] Y) (x : X) : ofEqEquiv h f x = f x :=
  (rfl)

@[simp]
theorem ofEqEquiv_symm_apply (h : φ = φ') (f : X →ₑ[φ'] Y) (x : X) :
    (ofEqEquiv h).symm f x = f x :=
  (rfl)

section Conj

variable {G X : Type*} [Group G] [MulAction G X]

/-- Translation by `g` is equivariant along conjugation by `g`:
`g • (h • x) = (g * h * g⁻¹) • (g • x)`. -/
def conjSMul (g : G) : X →ₑ[(MulAut.conj g).toMonoidHom] X where
  toFun x := g • x
  map_smul' h x := by simp [mul_smul]

@[simp]
theorem conjSMul_apply (g : G) (x : X) : conjSMul g x = g • x :=
  (rfl)

/-- The *inner twist* of a `σ`-equivariant self-map `φ` by `g` is the map `x ↦ g • φ x`. It is
equivariant along the inner twist `h ↦ g * σ h * g⁻¹` of `σ`. -/
def innerTwist {σ : G →* G} (φ : X →ₑ[σ] X) (g : G) :
    X →ₑ[(MulAut.conj g).toMonoidHom.comp σ] X :=
  haveI := MonoidHom.CompTriple.comp (φ := σ) (ψ := (MulAut.conj g).toMonoidHom)
  (conjSMul g).comp φ

@[simp]
theorem innerTwist_apply {σ : G →* G} (φ : X →ₑ[σ] X) (g : G) (x : X) :
    φ.innerTwist g x = g • φ x :=
  conjSMul_apply g (φ x)

end Conj

section StabilizerMap

variable {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y] {σ : G →* H}

/-- A map equivariant along `σ` sends the stabilizer of a point into the preimage under `σ` of the
stabilizer of its image. -/
theorem stabilizer_le_comap_stabilizer (f : X →ₑ[σ] Y) (x : X) :
    stabilizer G x ≤ (stabilizer H (f x)).comap σ := fun g hg ↦ by
  rw [Subgroup.mem_comap, mem_stabilizer_iff, ← map_smulₛₗ, mem_stabilizer_iff.mp hg]

/-- The homomorphism of stabilizers induced by `σ`, for a map `f` equivariant along `σ` and a point
`x` with `f x = y`. -/
def stabilizerMap (f : X →ₑ[σ] Y) {x : X} {y : Y} (h : f x = y) :
    stabilizer G x →* stabilizer H y :=
  (σ.comp (stabilizer G x).subtype).codRestrict (stabilizer H y) fun g ↦
    h ▸ f.stabilizer_le_comap_stabilizer x g.property

/-- The homomorphism of stabilizers induced by `σ` is `σ` on the underlying elements. -/
@[simp]
theorem coe_stabilizerMap_apply (f : X →ₑ[σ] Y) {x : X} {y : Y} (h : f x = y)
    (g : stabilizer G x) : (f.stabilizerMap h g : H) = σ g :=
  (rfl)

/-- The inclusions of the stabilizers intertwine the homomorphism of stabilizers with `σ`. -/
theorem subtype_comp_stabilizerMap (f : X →ₑ[σ] Y) {x : X} {y : Y} (h : f x = y) :
    (stabilizer H y).subtype.comp (f.stabilizerMap h) = σ.comp (stabilizer G x).subtype :=
  MonoidHom.ext fun g ↦ f.coe_stabilizerMap_apply h g

end StabilizerMap

end MulActionHom

/-- An equivariant permutation of `Y`, extended along an equivariant embedding of `Y` in `X` by
the identity outside its range, is an equivariant permutation of `X`. -/
theorem Equiv.Perm.viaEmbedding_smul {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
    (p : Equiv.Perm Y) (ι : Y ↪ X) (hp : ∀ (g : G) (y : Y), p (g • y) = g • p y)
    (hι : ∀ (g : G) (y : Y), ι (g • y) = g • ι y) (g : G) (x : X) :
    p.viaEmbedding ι (g • x) = g • p.viaEmbedding ι x := by
  by_cases hx : x ∈ Set.range ι
  · obtain ⟨y, rfl⟩ := hx
    rw [← hι, viaEmbedding_apply, viaEmbedding_apply, hp, hι]
  · rw [viaEmbedding_apply_of_notMem _ _ _ hx, viaEmbedding_apply_of_notMem]
    rintro ⟨y, hy⟩
    exact hx ⟨g⁻¹ • y, by rw [hι, hy, inv_smul_smul]⟩

namespace TauCeti

/-- Iterating an equivariant map also iterates the map on the acting scalars. -/
theorem iterate_smul_of_equivariant {V Y : Type*} [SMul V Y] {S : Y → Y} {d : V → V}
    (h : ∀ (v : V) (y : Y), S (v • y) = d v • S y)
    (v : V) (y : Y) (n : ℕ) : S^[n] (v • y) = d^[n] v • S^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, h,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

/-- Iterating a map compatible with a twisted scalar action iterates the scalar twist as well. -/
theorem iterate_map_smulₛₗ {R F M : Type*} {σ : R → R} [SMul R M] [FunLike F M M]
    [MulActionSemiHomClass F σ M M] (f : F) (n : ℕ) (r : R) (x : M) :
    f^[n] (r • x) = σ^[n] r • f^[n] x :=
  iterate_smul_of_equivariant (map_smulₛₗ f) r x n

/-- The iterates of an equivariant map preserve scalar multiplication. -/
theorem iterate_map_smul {R F M : Type*} [SMul R M] [FunLike F M M]
    [MulActionHomClass F R M M]
    (f : F) (n : ℕ) (r : R) (x : M) : f^[n] (r • x) = r • f^[n] x := by
  simpa only [Function.iterate_id, id_eq] using iterate_map_smulₛₗ (σ := id) f n r x

/-- If the iterate `f^[n]` of a map compatible with a twisted scalar action acts on `x` as a scalar
`c` fixed by the twist, then `f^[n * m]` acts on `x` as `c ^ m`. -/
theorem iterate_mul_apply_eq_pow_smul {R F M : Type*} {σ : R → R} [Monoid R] [MulAction R M]
    [FunLike F M M] [MulActionSemiHomClass F σ M M] (f : F) {n : ℕ} {c : R} {x : M}
    (hc : σ c = c) (hx : f^[n] x = c • x) (m : ℕ) : f^[n * m] x = c ^ m • x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, hx, iterate_map_smulₛₗ, Function.iterate_fixed hc,
      ih, smul_smul, pow_succ']

/-- If a map compatible with a twisted scalar action permutes `n` points cyclically, up to a factor
`c` at the wraparound which is fixed by the twist, then its `n`-th iterate multiplies each of them
by `c`. -/
theorem iterate_apply_eq_smul_of_finRotate {R F M : Type*} {σ : R → R} [Monoid R] [MulAction R M]
    [FunLike F M M] [MulActionSemiHomClass F σ M M] (f : F) {n : ℕ} {c : R} (hc : σ c = c)
    {v : Fin n → M}
    (hv : ∀ j, f (v j) = (if (j : ℕ) + 1 = n then c else 1) • v (finRotate n j)) (j : Fin n) :
    f^[n] (v j) = c • v j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero j.pos.ne'
  have h0 (k : ℕ) (hk : k < n + 1) : f^[k] (v 0) = v ⟨k, hk⟩ := by
    induction k with
    | zero => rw [Function.iterate_zero_apply, Fin.mk_zero]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih (by omega), hv, ite_eq_right (by simpa using hk.ne),
        one_smul, Fin.finRotate_mk hk]
  have hn : f^[n + 1] (v 0) = c • v 0 := by
    rw [Function.iterate_succ_apply', h0 n n.lt_succ_self, hv, ite_eq_left rfl,
      Fin.finRotate_mk_of_eq rfl, Fin.mk_zero]
  have hj := h0 j j.isLt
  rw [Fin.eta] at hj
  rw [← hj, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hn,
    iterate_map_smulₛₗ, Function.iterate_fixed hc]

open MulAction

open scoped Pointwise

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

section Stabilizer

variable {F : Type*} [FunLike F X Y] [MulActionHomClass F G X Y]

/-- The stabilizer of the preimage of a set of values of an equivariant map is the stabilizer of
the set. -/
theorem MulAction.stabilizer_preimage_of_subset_range (f : F) {s : Set Y}
    (hs : s ⊆ Set.range f) : stabilizer G (f ⁻¹' s) = stabilizer G s := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← Group.preimage_smul_set]
  refine Set.preimage_eq_preimage' ?_ hs
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, rfl⟩ := hs hy
  exact ⟨g • x, map_smul f g x⟩

/-- The stabilizer of the preimage of a set under a surjective equivariant map is the stabilizer
of the set. -/
theorem MulAction.stabilizer_preimage_of_surjective {f : F} (hf : Function.Surjective f)
    (s : Set Y) : stabilizer G (f ⁻¹' s) = stabilizer G s :=
  stabilizer_preimage_of_subset_range f (hf.range_eq ▸ Set.subset_univ s)

/-- The stabilizer of the image of a point under an equivariant map is the stabilizer of the
fibre through that point. -/
theorem MulAction.stabilizer_apply_eq_stabilizer_preimage (f : F) (x : X) :
    stabilizer G (f x) = stabilizer G (f ⁻¹' {f x}) := by
  rw [stabilizer_preimage_of_subset_range f (Set.singleton_subset_iff.mpr ⟨x, rfl⟩),
    stabilizer_singleton]

end Stabilizer

section OrbitRel

variable {F : Type*} [FunLike F X Y] [MulActionHomClass F G X Y]

/-- An injective equivariant map preserves and reflects the orbit relation. -/
theorem MulAction.orbitRel_apply_iff_of_injective {f : F} (hf : Function.Injective f)
    {x x' : X} : orbitRel G Y (f x) (f x') ↔ orbitRel G X x x' := by
  simp only [orbitRel_apply, mem_orbit_iff, ← map_smul, hf.eq_iff]

end OrbitRel

section Injective

/-- For a map injective on a set `s` containing the orbit of `x`, and equivariant at `x` along a
homomorphism `φ` of the acting groups, the stabilizer of `x` is the preimage under `φ` of the
stabilizer of the image of `x`. -/
theorem MulAction.comap_stabilizer_eq_of_injOn {H Z : Type*} [Group H] [MulAction H Z]
    {φ : G →* H} {f : X → Z} {s : Set X} (hf : Set.InjOn f s) {x : X} (hs : ∀ g : G, g • x ∈ s)
    (he : ∀ g : G, f (g • x) = φ g • f x) : (stabilizer H (f x)).comap φ = stabilizer G x := by
  have hx : x ∈ s := by simpa using hs 1
  ext g
  simp [← he, hf.eq_iff (hs g) hx]

/-- A map injective on a set `s` containing the orbit of `x`, and equivariant at `x`, sends `x` to
a point with the same stabilizer. This applies to an equivariant partial homeomorphism whose source
is invariant. -/
theorem MulAction.stabilizer_eq_of_injOn (f : X → Y) {s : Set X} (hf : Set.InjOn f s) {x : X}
    (hs : ∀ g : G, g • x ∈ s) (he : ∀ g : G, f (g • x) = g • f x) :
    stabilizer G (f x) = stabilizer G x := by
  simpa only [Subgroup.comap_id] using comap_stabilizer_eq_of_injOn (φ := MonoidHom.id G) hf hs
    fun g ↦ by rw [he, MonoidHom.id_apply]

/-- An injective map that is equivariant at `x` sends `x` to a point with the same stabilizer. -/
theorem MulAction.stabilizer_eq_of_injective (f : X → Y) (hf : Function.Injective f) {x : X}
    (he : ∀ g : G, f (g • x) = g • f x) : stabilizer G (f x) = stabilizer G x :=
  stabilizer_eq_of_injOn f hf.injOn (fun _ ↦ Set.mem_univ _) he

/-- A map injective on a set `s` containing the orbit of `x`, and equivariant at `x` along a
surjective homomorphism `φ` of the acting groups, sends `x` to a point whose stabilizer is the image
under `φ` of the stabilizer of `x`. -/
theorem MulAction.stabilizer_eq_map_of_injOn {H Z : Type*} [Group H] [MulAction H Z]
    {φ : G →* H} (hφ : Function.Surjective φ) {f : X → Z} {s : Set X} (hf : Set.InjOn f s) {x : X}
    (hs : ∀ g : G, g • x ∈ s) (he : ∀ g : G, f (g • x) = φ g • f x) :
    stabilizer H (f x) = (stabilizer G x).map φ := by
  rw [← comap_stabilizer_eq_of_injOn hf hs he, Subgroup.map_comap_eq_self_of_surjective hφ]

end Injective

section FixedPoints

variable {M : Type*} [Monoid M] [MulAction M X] [MulAction M Y]

/-- An injective map that is equivariant at `x` sends `x` to a fixed point exactly when `x` is a
fixed point. -/
theorem MulAction.apply_mem_fixedPoints_iff_of_injective {f : X → Y} (hf : Function.Injective f)
    {x : X} (hx : ∀ m : M, f (m • x) = m • f x) :
    f x ∈ fixedPoints M Y ↔ x ∈ fixedPoints M X := by
  simp only [mem_fixedPoints, ← hx, hf.eq_iff]

/-- A bijective equivariant map carries the fixed points onto the fixed points. -/
theorem MulAction.image_fixedPoints_of_bijective {f : X → Y} (hf : Function.Bijective f)
    (hfM : ∀ (m : M) (x : X), f (m • x) = m • f x) : f '' fixedPoints M X = fixedPoints M Y := by
  ext y
  obtain ⟨x, rfl⟩ := hf.2 y
  rw [hf.1.mem_set_image, apply_mem_fixedPoints_iff_of_injective hf.1 (hfM · x)]

end FixedPoints

end TauCeti

namespace MulActionHom

variable {G X Y ι : Type*} [Group G] [MulAction G X] [MulAction G Y]
  (c : ι → X)

/-- Evaluation of an equivariant map at orbit representatives takes values in the fixed points
of the respective stabilizers. -/
def evalFixedPoints (f : X →[G] Y) (i : ι) : fixedPoints (stabilizer G (c i)) Y :=
  ⟨f (c i), fun g ↦ by
    rw [Subgroup.smul_def, ← map_smul, mem_stabilizer_iff.mp g.property]⟩

@[simp]
theorem coe_evalFixedPoints (f : X →[G] Y) (i : ι) :
    (evalFixedPoints c f i : Y) = f (c i) :=
  (rfl)

/-- Evaluation on a family meeting every orbit determines an equivariant map. -/
theorem evalFixedPoints_injective (hcover : ∀ x : X, ∃ (g : G) (i : ι), g • c i = x) :
    Function.Injective (evalFixedPoints (G := G) (Y := Y) c) := by
  intro f f' h
  ext x
  obtain ⟨g, i, rfl⟩ := hcover x
  rw [map_smul, map_smul]
  exact congrArg (g • ·) (congrArg Subtype.val (congrFun h i))

/-- Stabilizer-fixed values give the same transported value whenever two translates of the
representatives coincide. -/
private theorem smul_eq_of_smul_representative_eq
    (hsep : ∀ (g : G) (i j : ι), g • c i = c j → i = j)
    (v : ∀ i, fixedPoints (stabilizer G (c i)) Y)
    {g h : G} {i j : ι} (heq : g • c i = h • c j) :
    g • (v i : Y) = h • (v j : Y) := by
  have hci : (h⁻¹ * g) • c i = c j := by simp [mul_smul, heq]
  obtain rfl := hsep _ _ _ hci
  have hfix := (v i).property ⟨h⁻¹ * g, mem_stabilizer_iff.mpr hci⟩
  exact inv_smul_eq_iff.mp (by simpa [Subgroup.smul_def, mul_smul] using hfix)

/-- Prescribing stabilizer-fixed values at pairwise distinct orbit representatives extends to
an equivariant map when those representatives meet every orbit. -/
theorem evalFixedPoints_surjective
    (hcover : ∀ x : X, ∃ (g : G) (i : ι), g • c i = x)
    (hsep : ∀ (g : G) (i j : ι), g • c i = c j → i = j) :
    Function.Surjective (evalFixedPoints (G := G) (Y := Y) c) := by
  intro v
  choose a j ha using hcover
  have hval {g : G} {i : ι} {x : X} (hx : g • c i = x) :
      a x • (v (j x) : Y) = g • (v i : Y) :=
    smul_eq_of_smul_representative_eq c hsep v ((ha x).trans hx.symm)
  refine ⟨⟨fun x ↦ a x • (v (j x) : Y), fun g x ↦ ?_⟩, ?_⟩
  · exact (hval (by rw [mul_smul, ha])).trans (mul_smul g (a x) _)
  · funext i
    apply Subtype.ext
    exact (hval (one_smul G (c i))).trans (one_smul G (v i : Y))

/-- Equivariant maps are classified by stabilizer-fixed values at one representative of each
orbit. No finiteness hypothesis on the groups or their orbit spaces is needed. -/
noncomputable def equivPiFixedPoints
    (hcover : ∀ x : X, ∃ (g : G) (i : ι), g • c i = x)
    (hsep : ∀ (g : G) (i j : ι), g • c i = c j → i = j) :
    (X →[G] Y) ≃ ∀ i, fixedPoints (stabilizer G (c i)) Y :=
  Equiv.ofBijective (evalFixedPoints c)
    ⟨evalFixedPoints_injective c hcover, evalFixedPoints_surjective c hcover hsep⟩

@[simp]
theorem coe_equivPiFixedPoints_apply
    (hcover : ∀ x : X, ∃ (g : G) (i : ι), g • c i = x)
    (hsep : ∀ (g : G) (i j : ι), g • c i = c j → i = j)
    (f : X →[G] Y) (i : ι) :
    ((equivPiFixedPoints c hcover hsep f) i : Y) = f (c i) :=
  (rfl)

/-- The extension of a family of fixed vectors takes the prescribed value at each representative. -/
@[simp]
theorem equivPiFixedPoints_symm_apply
    (hcover : ∀ x : X, ∃ (g : G) (i : ι), g • c i = x)
    (hsep : ∀ (g : G) (i j : ι), g • c i = c j → i = j)
    (v : ∀ i, fixedPoints (stabilizer G (c i)) Y) (i : ι) :
    (equivPiFixedPoints c hcover hsep).symm v (c i) = v i :=
  congrArg Subtype.val (congrFun ((equivPiFixedPoints c hcover hsep).apply_symm_apply v) i)

end MulActionHom

namespace TauCeti

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

/-- An equivariant map sends a point to a point whose stabilizer contains the stabilizer of the
first. -/
theorem _root_.MulActionHom.stabilizer_le_of_apply_eq (f : X →[G] Y) {x : X} {y : Y}
    (h : f x = y) : stabilizer G x ≤ stabilizer G y :=
  fun g hg ↦ by rw [mem_stabilizer_iff, ← h, ← map_smul, mem_stabilizer_iff.mp hg]

/-- An equivariant map `f : X →[G] Z` lifts along an equivariant map `π : Y →[G] Z` exactly when
every point `x` of `X` has a point over `f x` whose stabilizer contains the stabilizer of `x`. -/
theorem _root_.MulActionHom.exists_comp_eq_iff {Z : Type*} [MulAction G Z] (π : Y →[G] Z)
    (f : X →[G] Z) : (∃ f' : X →[G] Y, π.comp f' = f) ↔
      ∀ x : X, ∃ y : Y, stabilizer G x ≤ stabilizer G y ∧ π y = f x := by
  refine ⟨fun ⟨f', hf'⟩ x => ⟨f' x, f'.stabilizer_le_of_apply_eq rfl,
    by rw [← hf', MulActionHom.comp_apply]⟩, fun h => ?_⟩
  choose w hw hπw using h
  let c : orbitRel.Quotient G X → X := Quotient.out
  have hcover : ∀ x : X, ∃ (g : G) (q : orbitRel.Quotient G X), g • c q = x := by
    intro x
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp
      (orbitRel_apply.mp (Quotient.mk_out (s := orbitRel G X) x))
    exact ⟨g⁻¹, ⟦x⟧, inv_smul_eq_iff.mpr hg.symm⟩
  have hsep : ∀ (g : G) (q r : orbitRel.Quotient G X), g • c q = c r → q = r := by
    intro g q r h
    calc
      q = Quotient.mk'' (c q) := q.out_eq.symm
      _ = Quotient.mk'' (c r) := Quotient.sound
        (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨g⁻¹, inv_smul_eq_iff.mpr h.symm⟩))
      _ = r := r.out_eq
  obtain ⟨f', hf'⟩ := MulActionHom.evalFixedPoints_surjective c hcover hsep
    (fun q ↦ ⟨w (c q), fun g ↦ mem_stabilizer_iff.mp (hw (c q) g.property)⟩)
  refine ⟨f', MulActionHom.evalFixedPoints_injective c hcover ?_⟩
  funext q
  apply Subtype.ext
  have hval : f' (c q) = w (c q) := by
    simpa only [MulActionHom.coe_evalFixedPoints] using congrArg (fun v ↦ (v q : Y)) hf'
  simp only [MulActionHom.coe_evalFixedPoints, MulActionHom.comp_apply, hval, hπw]

/-- There is an equivariant map `X →[G] Y` exactly when the stabilizer of every point of `X` is
contained in the stabilizer of some point of `Y`. -/
theorem MulAction.nonempty_mulActionHom_iff :
    Nonempty (X →[G] Y) ↔ ∀ x : X, ∃ y : Y, stabilizer G x ≤ stabilizer G y := by
  -- An equivariant map to `Y` is the same as a lift of the map from `X` to the point.
  have h := (MulActionHom.toPUnit.{0} Y (@id G)).exists_comp_eq_iff (MulActionHom.toPUnit X id)
  exact ⟨fun ⟨f⟩ x => (h.mp ⟨f, MulActionHom.ext fun _ => rfl⟩ x).imp fun _ => And.left,
    fun h' => (h.mpr fun x => (h' x).imp fun _ hy => ⟨hy, rfl⟩).nonempty⟩

section EquivariantPerm

variable {a b : X}

/-- For points `a` and `b` with the same stabilizer, the bijection `g • a ↦ g • b` between their
orbits. Without the hypothesis the assignment is not well defined. The bijection is equivariant,
by `orbitEquivOfStabilizerEq_smul`. -/
noncomputable def MulAction.orbitEquivOfStabilizerEq (h : stabilizer G a = stabilizer G b) :
    orbit G a ≃ orbit G b :=
  (orbitEquivQuotientStabilizer G a).trans
    ((Subgroup.quotientEquivOfEq h).trans (orbitEquivQuotientStabilizer G b).symm)

/-- `orbitEquivOfStabilizerEq` sends `g • a` to `g • b`. -/
@[simp]
theorem MulAction.orbitEquivOfStabilizerEq_mk (h : stabilizer G a = stabilizer G b) (g : G) :
    orbitEquivOfStabilizerEq h ⟨g • a, mem_orbit a g⟩ = ⟨g • b, mem_orbit b g⟩ := by
  have hg : orbitEquivQuotientStabilizer G a ⟨g • a, mem_orbit a g⟩ = (g : G ⧸ stabilizer G a) :=
    (Equiv.eq_symm_apply _).mp (Subtype.ext (orbitEquivQuotientStabilizer_symm_apply G a g).symm)
  rw [orbitEquivOfStabilizerEq, Equiv.trans_apply, Equiv.trans_apply, hg,
    Subgroup.quotientEquivOfEq_mk]
  exact Subtype.ext (orbitEquivQuotientStabilizer_symm_apply G b g)

/-- `orbitEquivOfStabilizerEq` is equivariant. -/
@[simp]
theorem MulAction.orbitEquivOfStabilizerEq_smul (h : stabilizer G a = stabilizer G b) (g : G)
    (x : orbit G a) :
    orbitEquivOfStabilizerEq h (g • x) = g • orbitEquivOfStabilizerEq h x := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨k, rfl⟩ := mem_orbit_iff.mp hx
  have hk (c : X) : g • (⟨k • c, mem_orbit c k⟩ : orbit G c) =
      ⟨(g * k) • c, mem_orbit c (g * k)⟩ := Subtype.ext (mul_smul g k c).symm
  rw [hk a, orbitEquivOfStabilizerEq_mk, orbitEquivOfStabilizerEq_mk, hk b]

/-- The inverse of `orbitEquivOfStabilizerEq` is the bijection `g • b ↦ g • a`. -/
@[simp]
theorem MulAction.orbitEquivOfStabilizerEq_symm (h : stabilizer G a = stabilizer G b) :
    (orbitEquivOfStabilizerEq h).symm = orbitEquivOfStabilizerEq h.symm := by
  refine Equiv.ext fun ⟨x, hx⟩ ↦ ?_
  obtain ⟨k, rfl⟩ := mem_orbit_iff.mp hx
  rw [Equiv.symm_apply_eq, orbitEquivOfStabilizerEq_mk, orbitEquivOfStabilizerEq_mk]

/-- An equivariant permutation carries `a` to `b` exactly when `a` and `b` have the same
stabilizer. The two points need not lie in one orbit. -/
theorem MulAction.exists_perm_map_smul_apply_eq_iff :
    (∃ σ : Equiv.Perm X, (∀ (g : G) (x : X), σ (g • x) = g • σ x) ∧ σ a = b) ↔
      stabilizer G a = stabilizer G b := by
  refine ⟨fun ⟨σ, hσ, hab⟩ ↦ hab ▸ (stabilizer_eq_of_injective σ σ.injective (hσ · a)).symm,
    fun h ↦ ?_⟩
  let f := orbitEquivOfStabilizerEq h
  have hf : ∀ (g : G) (x : orbit G a), f (g • x) = g • f x := orbitEquivOfStabilizerEq_smul h
  have hfa : (f ⟨a, mem_orbit_self a⟩ : X) = b := by
    simpa using congrArg Subtype.val (orbitEquivOfStabilizerEq_mk h 1)
  obtain hab | hab := orbit.eq_or_disjoint (G := G) a b
  · -- On a common orbit, `g • a ↦ g • b` is a permutation of that orbit.
    let p : Equiv.Perm (orbit G a) := f.trans (Set.equivOfEq hab.symm)
    have hp (g : G) (x : orbit G a) : p (g • x) = g • p x := Subtype.ext (by simp [p, hf])
    refine ⟨p.viaEmbedding (Function.Embedding.subtype _),
      p.viaEmbedding_smul _ hp fun g x ↦ by simp, ?_⟩
    simpa [p, hfa] using p.viaEmbedding_apply (Function.Embedding.subtype _)
      ⟨a, mem_orbit_self a⟩
  · -- On disjoint orbits, exchange them by `g • a ↦ g • b` and its inverse.
    let p : Equiv.Perm (orbit G a ⊕ orbit G b) :=
      (Equiv.sumCongr f f.symm).trans (Equiv.sumComm _ _)
    have hf' (g : G) (x : orbit G b) : f.symm (g • x) = g • f.symm x := by
      rw [Equiv.symm_apply_eq, hf, Equiv.apply_symm_apply]
    have hp (g : G) (y : orbit G a ⊕ orbit G b) : p (g • y) = g • p y := by
      obtain x | x := y <;> simp [p, hf, hf']
    refine ⟨p.viaEmbedding (Function.Embedding.sumSet hab),
      p.viaEmbedding_smul _ hp fun g y ↦ by obtain x | x := y <;> simp, ?_⟩
    simpa [p, hfa] using p.viaEmbedding_apply (Function.Embedding.sumSet hab)
      (Sum.inl ⟨a, mem_orbit_self a⟩)

end EquivariantPerm

end TauCeti

namespace TauCeti

open MulAction

/-- A point has the same stabilizer in its orbit as in `X`. -/
@[simp]
theorem stabilizer_orbit_coe {G : Type*} {X : Type*} [Group G] [MulAction G X] {x : X}
    (y : orbit G x) : stabilizer G y = stabilizer G (y : X) :=
  (MulAction.stabilizer_eq_of_injective (Subtype.val : orbit G x → X) Subtype.val_injective
    fun _ ↦ MulAction.orbit.coe_smul).symm

/-- An equivariant function on `X` is constant on the fibres of `π` when these are the orbits of
`U` and `U` acts trivially on `Y`. -/
private theorem apply_eq_of_orbits {G X Y Z : Type*} [Group G] [MulAction G X] [MulAction G Y]
    {U : Subgroup G} [U.Normal] [MulAction (G ⧸ U) Y]
    (hW : ∀ (g : G) (y : Y), (g : G ⧸ U) • y = g • y) {π : X → Z}
    (hfib : ∀ x x', π x = π x' → ∃ u ∈ U, u • x = x')
    (f : {f : X → Y // ∀ (g : G) x, g • f x = f (g • x)}) {x x' : X} (h : π x = π x') :
    f.val x = f.val x' := by
  obtain ⟨u, hu, rfl⟩ := hfib x x' h
  rw [← f.property, smul_eq_self_of_mem_of_mk_smul_eq hW hu]

/-- **Equivariant functions on the orbits of `U`.** Let `π : X → Z` be a surjection onto a
`G ⧸ U`-set, compatible with the actions, whose fibres are the orbits of `U`, and let `G` act
on `Y` through `G ⧸ U`. Then the equivariant functions on `X` are the pullbacks along `π` of
those on `Z`. -/
noncomputable def MulAction.equivariantEquivOfOrbits {G X Y Z : Type*} [Group G] [MulAction G X]
    [MulAction G Y] {U : Subgroup G} [U.Normal] [MulAction (G ⧸ U) Y] [MulAction (G ⧸ U) Z]
    (hW : ∀ (g : G) (y : Y), (g : G ⧸ U) • y = g • y) (π : X → Z)
    (hπ : ∀ (g : G) x, π (g • x) = (g : G ⧸ U) • π x) (hsurj : Function.Surjective π)
    (hfib : ∀ x x', π x = π x' → ∃ u ∈ U, u • x = x') :
    {f : X → Y // ∀ (g : G) x, g • f x = f (g • x)} ≃
      {f : Z → Y // ∀ (δ : G ⧸ U) z, f (δ • z) = δ • f z} where
  toFun f := ⟨fun z ↦ f.val (Function.surjInv hsurj z), fun δ z ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective δ
    rw [hW, f.property]
    refine apply_eq_of_orbits hW hfib f ?_
    rw [hπ, Function.surjInv_eq hsurj, Function.surjInv_eq hsurj]⟩
  invFun F := ⟨fun x ↦ F.val (π x), fun g x ↦ by dsimp only; rw [hπ, F.property, hW]⟩
  left_inv f := Subtype.ext (funext fun x ↦
    apply_eq_of_orbits hW hfib f (Function.surjInv_eq hsurj (π x)))
  right_inv F := Subtype.ext (funext fun z ↦ by simp only [Function.surjInv_eq hsurj z])

/-- The function on `X` corresponding to `F` is `F ∘ π`. -/
@[simp]
theorem MulAction.equivariantEquivOfOrbits_symm_apply_coe {G X Y Z : Type*} [Group G]
    [MulAction G X] [MulAction G Y] {U : Subgroup G} [U.Normal] [MulAction (G ⧸ U) Y]
    [MulAction (G ⧸ U) Z] (hW : ∀ (g : G) (y : Y), (g : G ⧸ U) • y = g • y) (π : X → Z)
    (hπ : ∀ (g : G) x, π (g • x) = (g : G ⧸ U) • π x) (hsurj : Function.Surjective π)
    (hfib : ∀ x x', π x = π x' → ∃ u ∈ U, u • x = x')
    (F : {f : Z → Y // ∀ (δ : G ⧸ U) z, f (δ • z) = δ • f z}) (x : X) :
    ((equivariantEquivOfOrbits hW π hπ hsurj hfib).symm F).val x = F.val (π x) :=
  (rfl)

/-- The function on `Z` corresponding to `f` takes the value `f x` at `π x`. -/
@[simp]
theorem MulAction.equivariantEquivOfOrbits_apply_coe_apply {G X Y Z : Type*} [Group G]
    [MulAction G X] [MulAction G Y] {U : Subgroup G} [U.Normal] [MulAction (G ⧸ U) Y]
    [MulAction (G ⧸ U) Z] (hW : ∀ (g : G) (y : Y), (g : G ⧸ U) • y = g • y) (π : X → Z)
    (hπ : ∀ (g : G) x, π (g • x) = (g : G ⧸ U) • π x) (hsurj : Function.Surjective π)
    (hfib : ∀ x x', π x = π x' → ∃ u ∈ U, u • x = x')
    (f : {f : X → Y // ∀ (g : G) x, g • f x = f (g • x)}) (x : X) :
    (equivariantEquivOfOrbits hW π hπ hsurj hfib f).val (π x) = f.val x :=
  apply_eq_of_orbits hW hfib f (Function.surjInv_eq hsurj (π x))

/-- **Equivariant functions on the orbits of `U`.** Let `π : X → Z` be a surjection onto a
`G ⧸ U`-set, compatible with the actions, whose fibres are the orbits of `U`, and let `G` act
on `Y` through `G ⧸ U`. Then the equivariant functions on `X` are as many as those on
`Z`. -/
theorem MulAction.natCard_equivariant_eq_of_orbits {G X Y Z : Type*} [Group G] [MulAction G X]
    [MulAction G Y] {U : Subgroup G} [U.Normal] [MulAction (G ⧸ U) Y] [MulAction (G ⧸ U) Z]
    (hW : ∀ (g : G) (y : Y), (g : G ⧸ U) • y = g • y) (π : X → Z)
    (hπ : ∀ (g : G) x, π (g • x) = (g : G ⧸ U) • π x) (hsurj : Function.Surjective π)
    (hfib : ∀ x x', π x = π x' → ∃ u ∈ U, u • x = x') :
    Nat.card {f : X → Y // ∀ (g : G) x, g • f x = f (g • x)} =
      Nat.card {f : Z → Y // ∀ (δ : G ⧸ U) z, f (δ • z) = δ • f z} :=
  Nat.card_congr (equivariantEquivOfOrbits hW π hπ hsurj hfib)

end TauCeti
