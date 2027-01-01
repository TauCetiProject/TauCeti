/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice
public import TauCeti.LinearAlgebra.Pi.Map
public import TauCeti.RingTheory.Localization.Away.Basic
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.LinearAlgebra.Span.ScalarTower
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Base change of lattices over `B[1/n]` along ring maps

Let `n` be a natural number and `f : B →+* B'` a map of commutative rings such that `n` is a
nonzerodivisor of `B'`, so that `B'` embeds in `B'[1/n]`. A finite projective `B`-lattice `Λ` in
`B[1/n]^ι` then has a base change `Λ.awayNatCastBaseChange f`: the `B'`-span of the image of `Λ`
under the coordinatewise map `B[1/n]^ι → B'[1/n]^ι` induced by `f`
(`Localization.awayNatCastMap n f`). This is `TauCeti.ProjectiveLattice.baseChange` for the
algebra structures defined by `f`, so it is again a finite projective lattice, isomorphic to
`B' ⊗[B] Λ`.

Unlike `TauCeti.ProjectiveLattice.baseChange`, which takes the algebra structures as instances,
this operation is indexed by ring maps, and it is strictly functorial: base change along the
identity is the identity, and base change along `g ∘ f` is base change along `f` followed by
base change along `g`. It carries the standard lattice to the standard lattice, commutes with the
action of `GL ι (B[1/n])`, and preserves the pole bounds `s • Λ ⊆ Λ'` with the image of `s`, in
particular the bounds `TauCeti.ProjectiveLattice.IsBoundedBy` relative to the standard lattice.

For `B = W(R)` the Witt vectors of a reduced ring `R` of characteristic `p` and `n = p`, these are
the transition maps of the functor of lattices of the Witt vector affine Grassmannian of `GL_n`.

## Main declarations

* `Localization.coe_compLeftSemilinear_awayNatCastSemilinearMap`: the coordinatewise map
  `B[1/n]^ι → B'[1/n]^ι` induced by `f` underlies the semilinear map
  `(Localization.awayNatCastSemilinearMap n f).compLeftSemilinear ι` over `f`.
* `Localization.coe_compLeft_awayNatCastMap_id`,
  `Localization.compLeft_awayNatCastMap_comp_apply`: functoriality of this coordinatewise map.
* `TauCeti.ProjectiveLattice.awayNatCastBaseChange`: base change of a lattice in `B[1/n]^ι` along
  `f : B →+* B'`.
* `TauCeti.ProjectiveLattice.awayNatCastBaseChange_eq_baseChange`: it is
  `TauCeti.ProjectiveLattice.baseChange` for the algebra structures defined by `f`.
* `TauCeti.ProjectiveLattice.toSubmodule_awayNatCastBaseChange`: it is the `B'`-span of the
  coordinatewise image of the lattice.
* `TauCeti.ProjectiveLattice.toSubmodule_awayNatCastBaseChange_le_iff`: it lies in a submodule
  exactly when the coordinatewise image of every vector of the lattice does.
* `TauCeti.ProjectiveLattice.awayNatCastBaseChangeEquiv`: it is isomorphic to `B' ⊗[B] Λ`,
  naturally in `B'` (`TauCeti.ProjectiveLattice.awayNatCastBaseChangeEquiv_rTensor`).
* `TauCeti.ProjectiveLattice.awayNatCastBaseChangeMap`: the semilinear map from `Λ` to its base
  change, which exhibits it as a base change of modules
  (`TauCeti.ProjectiveLattice.isBaseChange_of_eq_awayNatCastBaseChangeMap`).
* `TauCeti.ProjectiveLattice.awayNatCastBaseChangeTrans`: for `Λ'` the base change of `Λ` along
  `f : B →+* B'`, the isomorphism `B'' ⊗[B] Λ ≃ B'' ⊗[B'] Λ'`.
* `TauCeti.ProjectiveLattice.compLeft_mem_awayNatCastBaseChange_iff`: whether it contains the image
  of a vector is detected by the linear functionals on the lattice.
* `TauCeti.ProjectiveLattice.awayNatCastBaseChange_mono`: inclusions are preserved.
* `TauCeti.ProjectiveLattice.awayNatCastBaseChange_id`,
  `TauCeti.ProjectiveLattice.awayNatCastBaseChange_comp`: functoriality.
* `TauCeti.ProjectiveLattice.awayNatCastBaseChange_bijective`: base change along a bijective ring
  map is bijective.
* `TauCeti.ProjectiveLattice.awayNatCastBaseChange_standard`: the standard lattice is preserved.
* `TauCeti.ProjectiveLattice.awayNatCastBaseChange_GL_smul`: compatibility with `GL ι (B[1/n])`,
  in particular with the multiples `n^k Λ`
  (`TauCeti.ProjectiveLattice.awayNatCastBaseChange_scalar_smul`).
* `TauCeti.ProjectiveLattice.smul_mem_awayNatCastBaseChange`,
  `TauCeti.ProjectiveLattice.IsBoundedBy.awayNatCastBaseChange`: pole bounds are preserved.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§8–9.
-/

public section

open Matrix
open scoped nonZeroDivisors TensorProduct

/-- Applying `Localization.awayNatCastSemilinearMap n f` at each coordinate is the coordinatewise
map of `Localization.awayNatCastMap n f`. -/
@[simp]
theorem Localization.coe_compLeftSemilinear_awayNatCastSemilinearMap {R S : Type*}
    [CommSemiring R] [CommSemiring S] (n : ℕ) (f : R →+* S) (ι : Type*) :
    ⇑((awayNatCastSemilinearMap n f).compLeftSemilinear ι) = (awayNatCastMap n f).compLeft ι := by
  funext v i
  simp

/-- The coordinatewise map of `Localization.awayNatCastMap n f` is semilinear over `f`. -/
@[simp]
theorem Localization.compLeft_awayNatCastMap_smul {R S : Type*} [CommSemiring R] [CommSemiring S]
    (n : ℕ) (f : R →+* S) {ι : Type*} (r : R) (v : ι → Localization.Away (n : R)) :
    (awayNatCastMap n f).compLeft ι (r • v) = f r • (awayNatCastMap n f).compLeft ι v := by
  simpa only [coe_compLeftSemilinear_awayNatCastSemilinearMap] using
    map_smulₛₗ ((awayNatCastSemilinearMap n f).compLeftSemilinear ι) r v

/-- The coordinatewise map of `Localization.awayNatCastMap n (RingHom.id R)` is the identity. -/
theorem Localization.coe_compLeft_awayNatCastMap_id {R : Type*} [CommSemiring R] (n : ℕ)
    (ι : Type*) : ⇑((awayNatCastMap n (RingHom.id R)).compLeft ι) = id := by
  funext v i
  simp

/-- The coordinatewise map of `Localization.awayNatCastMap n (g.comp f)` is the composite of those
for `f` and `g`. -/
theorem Localization.compLeft_awayNatCastMap_comp_apply {R S T : Type*} [CommSemiring R]
    [CommSemiring S] [CommSemiring T] (n : ℕ) (g : S →+* T) (f : R →+* S) {ι : Type*}
    (v : ι → Localization.Away (n : R)) :
    (awayNatCastMap n (g.comp f)).compLeft ι v =
      (awayNatCastMap n g).compLeft ι ((awayNatCastMap n f).compLeft ι v) := by
  funext i
  simp [awayNatCastMap_comp]

/-- The span of the image of a set under the coordinatewise map of
`Localization.awayNatCastMap n (g.comp f)` can be formed in two steps, taking the span also after
the first one. -/
theorem Localization.span_compLeft_awayNatCastMap_comp_image {R S T : Type*} [CommSemiring R]
    [CommSemiring S] [CommSemiring T] (n : ℕ) (f : R →+* S) (g : S →+* T) (ι : Type*)
    (s : Set (ι → Localization.Away (n : R))) :
    Submodule.span T ((awayNatCastMap n (g.comp f)).compLeft ι '' s) =
      Submodule.span T ((awayNatCastMap n g).compLeft ι ''
        Submodule.span S ((awayNatCastMap n f).compLeft ι '' s)) := by
  have h : ⇑((awayNatCastMap n (g.comp f)).compLeft ι) =
      (awayNatCastMap n g).compLeft ι ∘ (awayNatCastMap n f).compLeft ι :=
    funext (compLeft_awayNatCastMap_comp_apply n g f)
  -- The coordinatewise map induced by `g` is semilinear over `g`.
  rw [h, Set.image_comp, ← coe_compLeftSemilinear_awayNatCastSemilinearMap n g,
    Submodule.span_image_span]

namespace TauCeti.ProjectiveLattice

variable {B B' B'' : Type*} [CommRing B] [CommRing B'] [CommRing B''] {n : ℕ} {ι : Type*}

variable [Finite ι]

/-- The *base change* of a lattice `Λ` in `B[1/n]^ι` along a ring map `f : B →+* B'` in which
`n` is a nonzerodivisor of `B'`: the `B'`-span of the image of `Λ` under the coordinatewise map
`B[1/n]^ι → B'[1/n]^ι` induced by `f`
(`TauCeti.ProjectiveLattice.toSubmodule_awayNatCastBaseChange`). It is
`TauCeti.ProjectiveLattice.baseChange` for the algebra structures defined by `f`. -/
noncomputable def awayNatCastBaseChange (f : B →+* B')
    [FaithfulSMul B' (Localization.Away (n : B'))]
    (Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))) :
    ProjectiveLattice B' (Localization.Away (n : B')) (ι → Localization.Away (n : B')) :=
  letI := f.toAlgebra
  letI := (Localization.awayNatCastMap n f).toAlgebra
  haveI := Localization.isScalarTower_awayNatCastMap n f
  haveI := Localization.isLocalization_algebraMapSubmonoid_powers_natCast n f
  Λ.baseChange B' (Submonoid.powers (n : B)) (.finitePow ι (.linearMap _ _))

variable (f : B →+* B') [FaithfulSMul B' (Localization.Away (n : B'))]

/-- Base change along `f` is `TauCeti.ProjectiveLattice.baseChange` for the algebra structures
defined by `f` and by `Localization.awayNatCastMap n f`. -/
theorem awayNatCastBaseChange_eq_baseChange
    (Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))) :
    Λ.awayNatCastBaseChange f =
      (letI := f.toAlgebra
       letI := (Localization.awayNatCastMap n f).toAlgebra
       haveI := Localization.isScalarTower_awayNatCastMap n f
       haveI := Localization.isLocalization_algebraMapSubmonoid_powers_natCast n f
       Λ.baseChange B' (Submonoid.powers (n : B))
         (.finitePow ι (.linearMap (Localization.Away (n : B)) (Localization.Away (n : B'))))) :=
  (rfl)

/-- The base change of a lattice along `f` is the `B'`-span of the image of the lattice under the
coordinatewise map `B[1/n]^ι → B'[1/n]^ι` induced by `f`. -/
@[simp]
theorem toSubmodule_awayNatCastBaseChange
    (Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))) :
    (Λ.awayNatCastBaseChange f).toSubmodule =
      Submodule.span B' ((Localization.awayNatCastMap n f).compLeft ι '' Λ) := by
  let := f.toAlgebra
  let := (Localization.awayNatCastMap n f).toAlgebra
  have := Localization.isScalarTower_awayNatCastMap n f
  have := Localization.isLocalization_algebraMapSubmonoid_powers_natCast n f
  rw [awayNatCastBaseChange_eq_baseChange, toSubmodule_baseChange]
  exact congrArg _ (Set.image_congr fun _ _ ↦ funext fun _ ↦ by simp [RingHom.algebraMap_toAlgebra])

/-- The coordinatewise image of a vector of a lattice lies in the base change of the lattice. -/
theorem compLeft_mem_awayNatCastBaseChange
    {Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    {v : ι → Localization.Away (n : B)} (hv : v ∈ Λ) :
    (Localization.awayNatCastMap n f).compLeft ι v ∈ Λ.awayNatCastBaseChange f := by
  rw [← mem_toSubmodule, toSubmodule_awayNatCastBaseChange]
  exact Submodule.subset_span ⟨v, hv, rfl⟩

/-- The base change of `Λ` along `f` lies in a submodule `M` exactly when the coordinatewise image
of every vector of `Λ` does. -/
theorem toSubmodule_awayNatCastBaseChange_le_iff
    {Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    {M : Submodule B' (ι → Localization.Away (n : B'))} :
    (Λ.awayNatCastBaseChange f).toSubmodule ≤ M ↔
      ∀ v ∈ Λ, (Localization.awayNatCastMap n f).compLeft ι v ∈ M := by
  rw [toSubmodule_awayNatCastBaseChange, Submodule.span_le, Set.image_subset_iff]
  simp only [Set.subset_def, Set.mem_preimage, SetLike.mem_coe]

/-- The base change of `Λ` along `f` is the abstract base change `B' ⊗[B] Λ`. -/
noncomputable def awayNatCastBaseChangeEquiv
    (Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))) :
    letI := f.toAlgebra
    B' ⊗[B] Λ.toSubmodule ≃ₗ[B'] (Λ.awayNatCastBaseChange f).toSubmodule :=
  letI := f.toAlgebra
  letI := (Localization.awayNatCastMap n f).toAlgebra
  haveI := Localization.isScalarTower_awayNatCastMap n f
  haveI := Localization.isLocalization_algebraMapSubmonoid_powers_natCast n f
  Λ.baseChangeEquiv B' (Submonoid.powers (n : B)) (.finitePow ι (.linearMap _ _))

/-- The comparison sends `b ⊗ x` to `b` times the coordinatewise image of `x`. -/
@[simp]
theorem awayNatCastBaseChangeEquiv_tmul
    (Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B)))
    (b : B') (x : Λ.toSubmodule) :
    letI := f.toAlgebra
    (Λ.awayNatCastBaseChangeEquiv f (b ⊗ₜ x) : ι → Localization.Away (n : B')) =
      b • (Localization.awayNatCastMap n f).compLeft ι x := by
  let := f.toAlgebra
  let := (Localization.awayNatCastMap n f).toAlgebra
  have := Localization.isScalarTower_awayNatCastMap n f
  have := Localization.isLocalization_algebraMapSubmonoid_powers_natCast n f
  refine (baseChangeEquiv_tmul _ _ _ b x).trans (congrArg (b • ·) (funext fun i ↦ ?_))
  simp [RingHom.algebraMap_toAlgebra]

/-- **The comparison is natural.** Let `f : B →+* B'` and `f' : B →+* B''` be ring maps and
`φ : B' → B''` a map of `B`-algebras for the algebra structures they define. The comparison for `f'`
composed with `φ ⊗ Λ` is the comparison for `f` followed by the coordinatewise map
`B'[1/n]^ι → B''[1/n]^ι` induced by `φ`. -/
theorem awayNatCastBaseChangeEquiv_rTensor {B'' : Type*} [CommRing B'']
    [FaithfulSMul B'' (Localization.Away (n : B''))] (f' : B →+* B'')
    (Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))) :
    letI := f.toAlgebra
    letI := f'.toAlgebra
    ∀ (φ : B' →ₐ[B] B'') (z : B' ⊗[B] Λ.toSubmodule),
      (Λ.awayNatCastBaseChangeEquiv f' (φ.toLinearMap.rTensor _ z) :
          ι → Localization.Away (n : B'')) =
        (Localization.awayNatCastMap n (φ : B' →+* B'')).compLeft ι
          (Λ.awayNatCastBaseChangeEquiv f z) := by
  let := f.toAlgebra
  let := f'.toAlgebra
  intro φ z
  have hφ : (φ : B' →+* B'').comp f = f' := φ.comp_algebraMap
  induction z with
  | add z w hz hw => simp only [map_add, Submodule.coe_add, hz, hw]
  | tmul b x =>
    rw [LinearMap.rTensor_tmul, awayNatCastBaseChangeEquiv_tmul, awayNatCastBaseChangeEquiv_tmul,
      Localization.compLeft_awayNatCastMap_smul]
    refine congrArg (φ b • ·) (funext fun i ↦ ?_)
    simp only [← hφ, Localization.awayNatCastMap_comp, RingHom.compLeft_apply,
      Function.comp_apply, RingHom.comp_apply]

/-- The map `Λ → Λ'` from a lattice to its base change `Λ'` along `f` which applies
`B[1/n] → B'[1/n]` to the coordinates. -/
noncomputable def awayNatCastBaseChangeMap
    {Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    {Λ' : ProjectiveLattice B' (Localization.Away (n : B')) (ι → Localization.Away (n : B'))}
    (h : Λ.awayNatCastBaseChange f = Λ') : Λ.toSubmodule →ₛₗ[f] Λ'.toSubmodule :=
  ((Localization.awayNatCastSemilinearMap n f).compLeftSemilinear ι).restrict fun v hv ↦
    h ▸ (congrFun (Localization.coe_compLeftSemilinear_awayNatCastSemilinearMap n f ι) v).symm ▸
      compLeft_mem_awayNatCastBaseChange f hv

/-- The map from a lattice to its base change applies `B[1/n] → B'[1/n]` to the coordinates. -/
@[simp]
theorem coe_awayNatCastBaseChangeMap
    {Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    {Λ' : ProjectiveLattice B' (Localization.Away (n : B')) (ι → Localization.Away (n : B'))}
    (h : Λ.awayNatCastBaseChange f = Λ') (v : Λ.toSubmodule) :
    (awayNatCastBaseChangeMap f h v : ι → Localization.Away (n : B')) =
      (Localization.awayNatCastMap n f).compLeft ι v :=
  congrFun (Localization.coe_compLeftSemilinear_awayNatCastSemilinearMap n f ι) _

/-- The map from a lattice to its base change along the identity is the identity. -/
@[simp]
theorem awayNatCastBaseChangeMap_id [FaithfulSMul B (Localization.Away (n : B))]
    {Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    (h : Λ.awayNatCastBaseChange (.id B) = Λ) (v : Λ.toSubmodule) :
    awayNatCastBaseChangeMap (.id B) h v = v :=
  Subtype.ext <| (coe_awayNatCastBaseChangeMap _ h v).trans <|
    congrFun (Localization.coe_compLeft_awayNatCastMap_id n ι) _

/-- The map from a lattice `Λ` to its base change `Λ'` along `B → B'` is a base change of modules:
it induces an isomorphism `B' ⊗[B] Λ ≃ Λ'`. The map is written as a linear map `l`. -/
theorem isBaseChange_of_eq_awayNatCastBaseChangeMap [i : Algebra B B']
    {Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    {Λ' : ProjectiveLattice B' (Localization.Away (n : B')) (ι → Localization.Away (n : B'))}
    (h : Λ.awayNatCastBaseChange (algebraMap B B') = Λ') (l : Λ.toSubmodule →ₗ[B] Λ'.toSubmodule)
    (hl : ∀ v, l v = awayNatCastBaseChangeMap (algebraMap B B') h v) : IsBaseChange B' l := by
  -- Write the algebra structure as that defined by a ring map `f`.
  obtain ⟨f, hf⟩ : ∃ f : B →+* B', f.toAlgebra = i := ⟨algebraMap B B', toAlgebra_algebraMap⟩
  subst hf h
  let := f.toAlgebra
  refine .of_equiv (Λ.awayNatCastBaseChangeEquiv f) fun v ↦ Subtype.ext ?_
  -- `algebraMap B B'` is `f`, by definition of `f.toAlgebra`.
  exact (awayNatCastBaseChangeEquiv_tmul ..).trans <| (one_smul ..).trans <|
    (coe_awayNatCastBaseChangeMap f rfl v).symm.trans (congrArg Subtype.val (hl v).symm)

/-- `isBaseChange_of_eq_awayNatCastBaseChangeMap` for the algebra structure defined by `f`. -/
private theorem isBaseChange_awayNatCastBaseChangeMap
    {Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    {Λ' : ProjectiveLattice B' (Localization.Away (n : B')) (ι → Localization.Away (n : B'))}
    (h : Λ.awayNatCastBaseChange f = Λ') :
    letI := f.toAlgebra
    IsBaseChange B' ((awayNatCastBaseChangeMap f h).toLinearMapOfCompHom fun a v ↦
      (algebraMap_smul B' a v).symm) :=
  letI := f.toAlgebra
  isBaseChange_of_eq_awayNatCastBaseChangeMap h _
    (congrFun (LinearMap.coe_toLinearMapOfCompHom _ _))

/-- **Transitivity of base change.** If `Λ'` is the base change of `Λ` along `f : B →+* B'`, then
for `g : B' →+* B''` this is the canonical isomorphism `B'' ⊗[B] Λ ≃ B'' ⊗[B'] Λ'`, the inverse of
`IsBaseChange.cancelBaseChange`. It is compatible with the comparison maps to `B''[1/n]^ι`
(`TauCeti.ProjectiveLattice.awayNatCastBaseChangeEquiv_awayNatCastBaseChangeTrans`). -/
noncomputable def awayNatCastBaseChangeTrans (g : B' →+* B'') {k : B →+* B''} (hk : k = g.comp f)
    {Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    {Λ' : ProjectiveLattice B' (Localization.Away (n : B')) (ι → Localization.Away (n : B'))}
    (h : Λ.awayNatCastBaseChange f = Λ') :
    letI := k.toAlgebra
    letI := g.toAlgebra
    B'' ⊗[B] Λ.toSubmodule ≃ₗ[B''] B'' ⊗[B'] Λ'.toSubmodule :=
  letI := k.toAlgebra
  letI := g.toAlgebra
  letI := f.toAlgebra
  haveI : IsScalarTower B B' B'' := .of_algebraMap_eq' hk
  ((isBaseChange_awayNatCastBaseChangeMap f h).cancelBaseChange B'' B'').symm

/-- `awayNatCastBaseChangeTrans` sends `b ⊗ v` to `b ⊗ v'`, with `v'` the image of `v` in `Λ'`. -/
@[simp]
theorem awayNatCastBaseChangeTrans_tmul (g : B' →+* B'') {k : B →+* B''} (hk : k = g.comp f)
    {Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    {Λ' : ProjectiveLattice B' (Localization.Away (n : B')) (ι → Localization.Away (n : B'))}
    (h : Λ.awayNatCastBaseChange f = Λ') (b : B'') (v : Λ.toSubmodule) :
    letI := k.toAlgebra
    letI := g.toAlgebra
    awayNatCastBaseChangeTrans f g hk h (b ⊗ₜ v) = b ⊗ₜ awayNatCastBaseChangeMap f h v := by
  let := k.toAlgebra
  let := g.toAlgebra
  let := f.toAlgebra
  have : IsScalarTower B B' B'' := .of_algebraMap_eq' hk
  rw [awayNatCastBaseChangeTrans]
  exact ((isBaseChange_awayNatCastBaseChangeMap f h).cancelBaseChange_symm_tmul B'' b v).trans
    (congrArg (b ⊗ₜ ·) (congrFun (LinearMap.coe_toLinearMapOfCompHom _ _) v))

/-- `awayNatCastBaseChangeTrans` preserves the coordinates in `B''[1/n]`. -/
@[simp]
theorem awayNatCastBaseChangeEquiv_awayNatCastBaseChangeTrans
    [FaithfulSMul B'' (Localization.Away (n : B''))] (g : B' →+* B'') {k : B →+* B''}
    (hk : k = g.comp f)
    {Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    {Λ' : ProjectiveLattice B' (Localization.Away (n : B')) (ι → Localization.Away (n : B'))}
    (h : Λ.awayNatCastBaseChange f = Λ') :
    letI := k.toAlgebra
    letI := g.toAlgebra
    ∀ z : B'' ⊗[B] Λ.toSubmodule,
      (Λ'.awayNatCastBaseChangeEquiv g (awayNatCastBaseChangeTrans f g hk h z) :
          ι → Localization.Away (n : B'')) = Λ.awayNatCastBaseChangeEquiv k z := by
  let := k.toAlgebra
  let := g.toAlgebra
  intro z
  induction z with
  | add z w hz hw => simp only [map_add, Submodule.coe_add, hz, hw]
  | tmul b v =>
    rw [awayNatCastBaseChangeTrans_tmul, awayNatCastBaseChangeEquiv_tmul,
      awayNatCastBaseChangeEquiv_tmul, coe_awayNatCastBaseChangeMap]
    refine congrArg (b • ·) (funext fun i ↦ ?_)
    simp only [hk, Localization.awayNatCastMap_comp, RingHom.compLeft_apply,
      Function.comp_apply, RingHom.comp_apply]

/-- **Membership in a base change is detected by linear functionals.** Let `v` be a vector with
`n ^ m • v ∈ Λ`. The coordinatewise image of `v` lies in the base change of `Λ` along `f` exactly
when, for every linear functional `g` on `Λ`, the image `f (g (n ^ m • v))` is divisible by
`n ^ m`. -/
theorem compLeft_mem_awayNatCastBaseChange_iff
    {Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    {v : ι → Localization.Away (n : B)} {m : ℕ} (h : (n ^ m : B) • v ∈ Λ) :
    (Localization.awayNatCastMap n f).compLeft ι v ∈ Λ.awayNatCastBaseChange f ↔
      ∀ g : Module.Dual B Λ.toSubmodule, f (g ⟨(n ^ m : B) • v, h⟩) ∈
        Ideal.span {(n ^ m : B')} := by
  let := f.toAlgebra
  let E := Λ.awayNatCastBaseChangeEquiv f
  have hE : (E (1 ⊗ₜ ⟨(n ^ m : B) • v, h⟩) : ι → Localization.Away (n : B')) =
      (n ^ m : B') • (Localization.awayNatCastMap n f).compLeft ι v := by
    rw [awayNatCastBaseChangeEquiv_tmul, one_smul]
    funext i
    simp [Algebra.smul_def]
  -- Multiplication by `n ^ m` is injective on `B'[1/n]`.
  have hinj : IsSMulRegular (ι → Localization.Away (n : B')) (n ^ m : B') := by
    have hu := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (n : B'))
      (n : B')).pow m
    rw [← map_pow] at hu
    simpa only [IsSMulRegular, algebraMap_smul] using
      hu.isSMulRegular (ι → Localization.Away (n : B'))
  -- The functionals detect divisibility by `n ^ m` in the projective module `B' ⊗[B] Λ`.
  have hdual := Module.Dual.forall_baseChange_apply_mem_iff (Ideal.span {(n ^ m : B')})
    ((1 : B') ⊗ₜ[B] (⟨(n ^ m : B) • v, h⟩ : Λ.toSubmodule))
  simp only [Module.Dual.baseChange_apply_one_tmul, RingHom.algebraMap_toAlgebra] at hdual
  rw [hdual, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  refine ⟨fun hv ↦ ⟨E.symm ⟨_, hv⟩, Submodule.mem_top, E.injective (Subtype.ext ?_)⟩,
    fun ⟨w, _, hw⟩ ↦ ?_⟩
  · rw [map_smul, LinearEquiv.apply_symm_apply, hE, Submodule.coe_smul]
  · have hw' := congrArg (fun z ↦ (E z : ι → Localization.Away (n : B'))) hw
    simp only [map_smul, Submodule.coe_smul, hE] at hw'
    exact hinj hw' ▸ (E w).property

/-- Base change along `f` preserves inclusions of lattices. -/
@[gcongr]
theorem awayNatCastBaseChange_mono
    {Λ Λ' : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    (h : Λ ≤ Λ') : Λ.awayNatCastBaseChange f ≤ Λ'.awayNatCastBaseChange f := by
  rw [← toSubmodule_le_toSubmodule, toSubmodule_awayNatCastBaseChange_le_iff]
  exact fun v hv ↦ compLeft_mem_awayNatCastBaseChange f (h hv)

/-- Along a surjective ring map `f`, the base change of a lattice is its coordinatewise image. -/
theorem mem_awayNatCastBaseChange_iff_of_surjective (hf : Function.Surjective f)
    {Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    {w : ι → Localization.Away (n : B')} : w ∈ Λ.awayNatCastBaseChange f ↔
      ∃ v ∈ Λ, (Localization.awayNatCastMap n f).compLeft ι v = w := by
  have : RingHomSurjective f := ⟨hf⟩
  let c := (Localization.awayNatCastSemilinearMap n f).compLeftSemilinear ι
  have hc (v) : c v = (Localization.awayNatCastMap n f).compLeft ι v :=
    congrFun (Localization.coe_compLeftSemilinear_awayNatCastSemilinearMap n f ι) v
  refine ⟨fun hw ↦ ?_, fun ⟨v, hv, h⟩ ↦ h ▸ compLeft_mem_awayNatCastBaseChange f hv⟩
  -- As `f` is surjective, the image of `Λ` is a submodule over `B'`.
  obtain ⟨v, hv, h⟩ := (toSubmodule_awayNatCastBaseChange_le_iff f (M := Λ.toSubmodule.map c)).mpr
    (fun v hv ↦ ⟨v, hv, hc v⟩) hw
  exact ⟨v, hv, (hc v).symm.trans h⟩

/-- Base change along the identity is the identity. -/
@[simp]
theorem awayNatCastBaseChange_id [FaithfulSMul B (Localization.Away (n : B))]
    (Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))) :
    Λ.awayNatCastBaseChange (RingHom.id B) = Λ := by
  rw [← toSubmodule_inj, toSubmodule_awayNatCastBaseChange,
    Localization.coe_compLeft_awayNatCastMap_id, Set.image_id]
  exact Submodule.span_eq Λ.toSubmodule

/-- If every vector `v` of `Λ` has `s • v ∈ Λ'`, then the same holds for the base changes, with the
image `f s` of `s`. For `s` a power of `n` this says that base change preserves pole bounds. -/
theorem smul_mem_awayNatCastBaseChange
    {Λ Λ' : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    {s : B} (h : ∀ v ∈ Λ, s • v ∈ Λ') {w : ι → Localization.Away (n : B')}
    (hw : w ∈ Λ.awayNatCastBaseChange f) : f s • w ∈ Λ'.awayNatCastBaseChange f := by
  let := f.toAlgebra
  let := (Localization.awayNatCastMap n f).toAlgebra
  have := Localization.isScalarTower_awayNatCastMap n f
  have := Localization.isLocalization_algebraMapSubmonoid_powers_natCast n f
  rw [awayNatCastBaseChange_eq_baseChange] at hw ⊢
  simpa only [RingHom.algebraMap_toAlgebra] using smul_mem_baseChange (B' := B') _ _ h hw

variable [FaithfulSMul B'' (Localization.Away (n : B''))]

/-- Base change along `g ∘ f` is base change along `f` followed by base change along `g`. -/
theorem awayNatCastBaseChange_comp (g : B' →+* B'')
    (Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))) :
    Λ.awayNatCastBaseChange (g.comp f) = (Λ.awayNatCastBaseChange f).awayNatCastBaseChange g := by
  rw [← toSubmodule_inj]
  simp only [toSubmodule_awayNatCastBaseChange, ← coe_toSubmodule]
  exact Localization.span_compLeft_awayNatCastMap_comp_image n f g ι _

/-- The maps from a lattice to its base changes compose. -/
@[simp]
theorem awayNatCastBaseChangeMap_comp_awayNatCastBaseChangeMap {g : B' →+* B''} {k : B →+* B''}
    [hk : RingHomCompTriple f g k]
    {Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    {Λ' : ProjectiveLattice B' (Localization.Away (n : B')) (ι → Localization.Away (n : B'))}
    {Λ'' : ProjectiveLattice B'' (Localization.Away (n : B'')) (ι → Localization.Away (n : B''))}
    (h : Λ.awayNatCastBaseChange f = Λ') (h' : Λ'.awayNatCastBaseChange g = Λ'') :
    (awayNatCastBaseChangeMap g h').comp (awayNatCastBaseChangeMap f h) =
      awayNatCastBaseChangeMap k (by rw [← hk.comp_eq, awayNatCastBaseChange_comp, h, h']) := by
  ext v i
  simp only [LinearMap.comp_apply, coe_awayNatCastBaseChangeMap, ← hk.comp_eq,
    Localization.awayNatCastMap_comp, RingHom.compLeft_apply, Function.comp_apply,
    RingHom.comp_apply]

/-- Base change of lattices along a bijective ring map is bijective. -/
theorem awayNatCastBaseChange_bijective (hf : Function.Bijective f) :
    Function.Bijective (awayNatCastBaseChange f :
      ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B)) → _) := by
  have : FaithfulSMul B (Localization.Away (n : B)) := by
    refine (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (Function.Injective.of_comp (f := Localization.awayNatCastMap n f) ?_)
    simpa only [Function.comp_def, Localization.awayNatCastMap_algebraMap] using
      (FaithfulSMul.algebraMap_injective B' (Localization.Away (n : B'))).comp hf.1
  let e := RingEquiv.ofBijective f hf
  refine Function.bijective_iff_has_inverse.mpr
    ⟨awayNatCastBaseChange (e.symm : B' →+* B), fun Λ ↦ ?_, fun Λ ↦ ?_⟩
  · have h : (e.symm : B' →+* B).comp f = RingHom.id B := e.symm_toRingHom_comp_toRingHom
    rw [← awayNatCastBaseChange_comp, h, awayNatCastBaseChange_id]
  · have h : f.comp (e.symm : B' →+* B) = RingHom.id B' := e.toRingHom_comp_symm_toRingHom
    rw [← awayNatCastBaseChange_comp, h, awayNatCastBaseChange_id]

/-- The base change of the standard lattice is the standard lattice. -/
@[simp]
theorem awayNatCastBaseChange_standard [FaithfulSMul B (Localization.Away (n : B))] :
    (standard B (Localization.Away (n : B)) ι).awayNatCastBaseChange f =
      standard B' (Localization.Away (n : B')) ι := by
  let := f.toAlgebra
  let := (Localization.awayNatCastMap n f).toAlgebra
  have := Localization.isScalarTower_awayNatCastMap n f
  have := Localization.isLocalization_algebraMapSubmonoid_powers_natCast n f
  exact baseChange_standard (B' := B') (Submonoid.powers (n : B)) ι

/-- Base change commutes with the action of the general linear group: the base change of `g • Λ`
is the image of `g` in `GL ι (B'[1/n])` applied to the base change of `Λ`. -/
theorem awayNatCastBaseChange_GL_smul [Fintype ι] [DecidableEq ι]
    (g : GL ι (Localization.Away (n : B)))
    (Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))) :
    (g • Λ).awayNatCastBaseChange f =
      GeneralLinearGroup.map (Localization.awayNatCastMap n f) g • Λ.awayNatCastBaseChange f := by
  let := f.toAlgebra
  let := (Localization.awayNatCastMap n f).toAlgebra
  have := Localization.isScalarTower_awayNatCastMap n f
  have := Localization.isLocalization_algebraMapSubmonoid_powers_natCast n f
  exact baseChange_GL_smul (B' := B') (Submonoid.powers (n : B)) g Λ

/-- Base change along `f : B →+* B'` carries the multiple `n^k Λ` of a lattice `Λ` to the multiple
`n^k` of its base change. -/
theorem awayNatCastBaseChange_scalar_smul [Fintype ι] [DecidableEq ι] (k : ℤ)
    (hB : IsUnit (algebraMap B (Localization.Away (n : B)) n))
    (hB' : IsUnit (algebraMap B' (Localization.Away (n : B')) n))
    (Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))) :
    (GeneralLinearGroup.scalar ι (hB.unit ^ k) • Λ).awayNatCastBaseChange f =
      GeneralLinearGroup.scalar ι (hB'.unit ^ k) • Λ.awayNatCastBaseChange f := by
  rw [awayNatCastBaseChange_GL_smul, GeneralLinearGroup.map_scalar, map_zpow,
    Localization.unitsMap_awayNatCastMap_unit n f hB hB']

/-- Base change preserves bounds: if `Λ` is bounded by `s`, its base change along `f` is bounded by
`f s`. -/
theorem IsBoundedBy.awayNatCastBaseChange [FaithfulSMul B (Localization.Away (n : B))] {s : B}
    {Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    (h : Λ.IsBoundedBy s) : (Λ.awayNatCastBaseChange f).IsBoundedBy (f s) := by
  let := f.toAlgebra
  let := (Localization.awayNatCastMap n f).toAlgebra
  have := Localization.isScalarTower_awayNatCastMap n f
  have := Localization.isLocalization_algebraMapSubmonoid_powers_natCast n f
  rw [awayNatCastBaseChange_eq_baseChange]
  simpa only [RingHom.algebraMap_toAlgebra] using h.baseChange (B' := B') _

end TauCeti.ProjectiveLattice
