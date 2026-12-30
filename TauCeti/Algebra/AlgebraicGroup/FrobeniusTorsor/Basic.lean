/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Galois.Torsor

/-!
# Torsors with a Frobenius

Let `G = Spec H` be a flat affine group over `k`, let `L` be a commutative `k`-algebra and let `σ`
be a `k`-algebra endomorphism of `L`. A **`σ`-torsor** is a `G`-torsor `P` over `Spec L` together
with an isomorphism `P ≅ σ^* P` of `G`-torsors. For a nonarchimedean local field `k` with
uniformizer `π`, the case `L = k ⊗ W_π(R)`, for a perfect algebra `R` over the residue field of `k`,
with its Frobenius `σ`, gives the families of `G`-isocrystals over `R`.

On coordinate rings, `P` is a comodule algebra `A` with `TauCeti.ComoduleAlgebra.IsTorsor k H L A`,
and a map `P → σ^* P` is a `σ`-semilinear endomorphism `frob` of the `k`-algebra `A` that
intertwines the coactions: its linearization `L ⊗[L, σ] A → A` is the map of coordinate rings. A map
of torsors is an isomorphism, so nothing more has to be required: the linearization is bijective.

More generally, let `θ : L → L'` be a map to the base of a second `σ'`-torsor. The maps of torsors
covering `Spec L' → Spec L` and commuting with the Frobenii are the `θ`-semilinear maps of
coordinate rings of `TauCeti.FrobeniusTorsor.SemilinearHom`. For `θ = id` they are the morphisms of
a category, which is a groupoid.

## Main definitions

* `TauCeti.FrobeniusTorsor H σ`: the `G`-torsors over `L` with a Frobenius over `σ`.
* `TauCeti.FrobeniusTorsor.SemilinearHom θ P Q`: the maps from the coordinate ring of `P` to that of
  `Q` which are `θ`-semilinear and respect the coactions and the Frobenii.
* `TauCeti.FrobeniusTorsor.Hom P Q`: the maps `P ⟶ Q` over the identity of `L`, and the groupoid
  they form.

## Main results

* `TauCeti.FrobeniusTorsor.SemilinearHom.comp_eq_comp`: if there is a map over `θ`, then `θ`
  intertwines the endomorphisms of the base rings.
* `TauCeti.FrobeniusTorsor.SemilinearHom.bijective`: a map over the identity is bijective.

## References

* R. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §1 and §3.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §III.2.
-/

public section

open CategoryTheory

namespace TauCeti

universe u v w

variable {k : Type w} [CommSemiring k]

/-- **A `G`-torsor with a Frobenius**, for a flat affine group `G = Spec H` over `k`, and for an
endomorphism `σ` of a `k`-algebra `L`: a `G`-torsor `P` over `Spec L` with an isomorphism
`P ≅ σ^* P`. It is given by the coordinate ring of `P` and the `σ`-semilinear endomorphism of it
whose linearization is the map of coordinate rings of the isomorphism. -/
structure FrobeniusTorsor (H : Type v) [Semiring H] [Bialgebra k H] {L : Type u} [CommRing L]
    [Algebra k L] (σ : L →ₐ[k] L) where
  /-- The coordinate ring of the torsor. -/
  carrier : Type (max u v)
  [commRing : CommRing carrier]
  [algebra : Algebra k carrier]
  [algebraBase : Algebra L carrier]
  [isScalarTower : IsScalarTower k L carrier]
  [comoduleAlgebra : ComoduleAlgebra k H carrier]
  /-- The coordinate ring is that of a torsor. -/
  isTorsor : ComoduleAlgebra.IsTorsor k H L carrier
  /-- The Frobenius. -/
  frob : carrier →ₐ[k] carrier
  /-- The Frobenius is semilinear over `σ`. -/
  frob_algebraMap (l : L) : frob (algebraMap L carrier l) = algebraMap L carrier (σ l)
  /-- The Frobenius commutes with the action of the group. -/
  coact_frob (a : carrier) : Comodule.coact (R := k) (C := H) (frob a) =
    Algebra.TensorProduct.map frob (AlgHom.id k H) (Comodule.coact (R := k) (C := H) a)

namespace FrobeniusTorsor

attribute [instance] commRing algebra algebraBase isScalarTower comoduleAlgebra
attribute [simp] frob_algebraMap

variable {H : Type v} [Semiring H] [Bialgebra k H]
  {L L' L'' : Type u} [CommRing L] [Algebra k L] [CommRing L'] [Algebra k L']
  [CommRing L''] [Algebra k L'']
  {σ : L →ₐ[k] L} {σ' : L' →ₐ[k] L'} {σ'' : L'' →ₐ[k] L''}

/-- The maps from the coordinate ring of `P` to that of `Q` that are semilinear over `θ : L → L'`
and respect the coactions and the Frobenii: the equivariant maps from the total space of `Q` to
that of `P` covering `Spec L' → Spec L` and commuting with the Frobenii. -/
structure SemilinearHom (θ : L →ₐ[k] L') (P : FrobeniusTorsor H σ) (Q : FrobeniusTorsor H σ') where
  /-- The map of coordinate rings. -/
  toAlgHom : P.carrier →ₐ[k] Q.carrier
  /-- The map is semilinear. -/
  map_algebraMap (l : L) :
    toAlgHom (algebraMap L P.carrier l) = algebraMap L' Q.carrier (θ l)
  /-- The map respects the coactions. -/
  coact_map (a : P.carrier) : Comodule.coact (R := k) (C := H) (toAlgHom a) =
    Algebra.TensorProduct.map toAlgHom (AlgHom.id k H) (Comodule.coact (R := k) (C := H) a)
  /-- The map commutes with the Frobenii. -/
  map_frob (a : P.carrier) : toAlgHom (P.frob a) = Q.frob (toAlgHom a)

namespace SemilinearHom

attribute [simp] map_algebraMap map_frob

variable {P : FrobeniusTorsor H σ} {Q : FrobeniusTorsor H σ'} {S : FrobeniusTorsor H σ''}
  {θ : L →ₐ[k] L'} {θ' : L' →ₐ[k] L''} {θ'' : L →ₐ[k] L''}

@[ext]
theorem ext {φ ψ : SemilinearHom θ P Q} (h : ∀ a, φ.toAlgHom a = ψ.toAlgHom a) : φ = ψ := by
  cases φ
  cases ψ
  congr
  exact AlgHom.ext h

variable (P) in
/-- The identity, as a map over the identity of `L`. -/
def id : SemilinearHom (AlgHom.id k L) P P where
  toAlgHom := AlgHom.id k P.carrier
  map_algebraMap _ := rfl
  coact_map a := by simp
  map_frob _ := rfl

variable (P) in
@[simp]
theorem toAlgHom_id : (id P).toAlgHom = AlgHom.id k P.carrier :=
  (rfl)

variable (P) in
/-- The Frobenius of `P`, as a map over `σ`. -/
def frobenius : SemilinearHom σ P P where
  toAlgHom := P.frob
  map_algebraMap := P.frob_algebraMap
  coact_map := P.coact_frob
  map_frob _ := rfl

variable (P) in
@[simp]
theorem toAlgHom_frobenius : (frobenius P).toAlgHom = P.frob :=
  (rfl)

/-- The composite of a map over `θ` with a map over `θ'`, over any `θ''` equal to the composite of
`θ` and `θ'`. -/
def comp (ψ : SemilinearHom θ' Q S) (φ : SemilinearHom θ P Q) (h : θ'.comp θ = θ'') :
    SemilinearHom θ'' P S where
  toAlgHom := ψ.toAlgHom.comp φ.toAlgHom
  map_algebraMap l := by simp [← h]
  coact_map := ComoduleAlgebra.coact_comp_apply ψ.coact_map φ.coact_map
  map_frob a := by simp

@[simp]
theorem toAlgHom_comp (ψ : SemilinearHom θ' Q S) (φ : SemilinearHom θ P Q)
    (h : θ'.comp θ = θ'') : (ψ.comp φ h).toAlgHom = ψ.toAlgHom.comp φ.toAlgHom :=
  (rfl)

/-- If there is a map over `θ` between torsors with Frobenii over `σ` and `σ'`, then `θ` intertwines
`σ` with `σ'`: the base ring of a torsor embeds in its coordinate ring. -/
theorem comp_eq_comp (φ : SemilinearHom θ P Q) : σ'.comp θ = θ.comp σ := by
  have := Q.isTorsor.faithfullyFlat
  refine AlgHom.ext fun l ↦ FaithfulSMul.algebraMap_injective L' Q.carrier ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, ← frob_algebraMap, ← φ.map_algebraMap, ← φ.map_frob,
    frob_algebraMap, φ.map_algebraMap]

/-- The algebra map over `L` underlying a map over the identity of `L`. -/
def toAlgHomOver {P Q : FrobeniusTorsor H σ} (φ : SemilinearHom (AlgHom.id k L) P Q) :
    P.carrier →ₐ[L] Q.carrier where
  toRingHom := φ.toAlgHom.toRingHom
  commutes' := φ.map_algebraMap

@[simp]
theorem toAlgHomOver_apply {P Q : FrobeniusTorsor H σ} (φ : SemilinearHom (AlgHom.id k L) P Q)
    (a : P.carrier) : φ.toAlgHomOver a = φ.toAlgHom a :=
  (rfl)

/-- **A map of torsors is an isomorphism**: a map over the identity of `L` is bijective. -/
theorem bijective {P Q : FrobeniusTorsor H σ} (φ : SemilinearHom (AlgHom.id k L) P Q) :
    Function.Bijective φ.toAlgHom := by
  have h : φ.toAlgHomOver.restrictScalars k = φ.toAlgHom := AlgHom.ext φ.toAlgHomOver_apply
  exact Q.isTorsor.bijective_of_coact_eq P.isTorsor.bijective_galoisMap φ.toAlgHomOver fun a ↦ by
    rw [toAlgHomOver_apply, φ.coact_map, h]

/-- The inverse of a map over the identity of `L`. -/
noncomputable def symm {P Q : FrobeniusTorsor H σ} (φ : SemilinearHom (AlgHom.id k L) P Q) :
    SemilinearHom (AlgHom.id k L) Q P :=
  let e := AlgEquiv.ofBijective φ.toAlgHom φ.bijective
  have he : (e : P.carrier →ₐ[k] Q.carrier) = φ.toAlgHom := AlgEquiv.toAlgHom_ofBijective _ _
  { toAlgHom := e.symm.toAlgHom
    map_algebraMap l := e.symm_apply_eq.2 (φ.map_algebraMap l).symm
    coact_map := ComoduleAlgebra.coact_symm_apply (he ▸ φ.coact_map)
    map_frob a := by
      obtain ⟨a, rfl⟩ := e.surjective a
      refine e.symm_apply_eq.2 ((φ.map_frob a).symm.trans ?_)
      exact congrArg (fun a ↦ e (P.frob a)) (e.symm_apply_apply a).symm }

@[simp]
theorem symm_toAlgHom_toAlgHom_apply {P Q : FrobeniusTorsor H σ}
    (φ : SemilinearHom (AlgHom.id k L) P Q) (a : P.carrier) :
    φ.symm.toAlgHom (φ.toAlgHom a) = a := by
  rw [symm]
  exact (AlgEquiv.ofBijective φ.toAlgHom φ.bijective).symm_apply_apply a

@[simp]
theorem toAlgHom_symm_toAlgHom_apply {P Q : FrobeniusTorsor H σ}
    (φ : SemilinearHom (AlgHom.id k L) P Q) (a : Q.carrier) :
    φ.toAlgHom (φ.symm.toAlgHom a) = a := by
  rw [symm]
  exact (AlgEquiv.ofBijective φ.toAlgHom φ.bijective).apply_symm_apply a

end SemilinearHom

/-! ### The groupoid of torsors with a Frobenius -/

/-- A morphism `P ⟶ Q` of torsors with a Frobenius: an equivariant map over `L` that commutes with
the Frobenii. It is given by its map of coordinate rings, which goes from that of `Q` to that of
`P`. -/
@[ext]
structure Hom (P Q : FrobeniusTorsor H σ) where
  /-- The map of coordinate rings. -/
  comorphism : SemilinearHom (AlgHom.id k L) Q P

noncomputable instance : Groupoid (FrobeniusTorsor H σ) where
  Hom := Hom
  id P := ⟨.id P⟩
  comp f g := ⟨f.comorphism.comp g.comorphism (AlgHom.id_comp _)⟩
  inv f := ⟨f.comorphism.symm⟩
  inv_comp f := Hom.ext (SemilinearHom.ext fun a ↦ by simp)
  comp_inv f := Hom.ext (SemilinearHom.ext fun a ↦ by simp)

variable {P Q S : FrobeniusTorsor H σ}

/-- Morphisms are determined by their maps of coordinate rings. -/
@[ext]
theorem hom_ext {f g : P ⟶ Q}
    (h : ∀ a, f.comorphism.toAlgHom a = g.comorphism.toAlgHom a) : f = g :=
  Hom.ext (SemilinearHom.ext h)

@[simp]
theorem comorphism_id : Hom.comorphism (𝟙 P) = .id P :=
  (rfl)

@[simp]
theorem comorphism_comp (f : P ⟶ Q) (g : Q ⟶ S) :
    (f ≫ g).comorphism = f.comorphism.comp g.comorphism (AlgHom.id_comp _) :=
  (rfl)

/-- The maps of coordinate rings of the two directions of an isomorphism are inverse to each
other. -/
@[simp]
theorem inv_comorphism_hom_comorphism_apply (e : P ≅ Q) (a : Q.carrier) :
    e.inv.comorphism.toAlgHom (e.hom.comorphism.toAlgHom a) = a := by
  have h := congr(($e.inv_hom_id).comorphism.toAlgHom a)
  rw [comorphism_comp] at h
  simpa using h

/-- The maps of coordinate rings of the two directions of an isomorphism are inverse to each
other. -/
@[simp]
theorem hom_comorphism_inv_comorphism_apply (e : P ≅ Q) (a : P.carrier) :
    e.hom.comorphism.toAlgHom (e.inv.comorphism.toAlgHom a) = a := by
  have h := congr(($e.hom_inv_id).comorphism.toAlgHom a)
  rw [comorphism_comp] at h
  simpa using h

@[simp]
theorem comorphism_inv (f : P ⟶ Q) : (inv f).comorphism = f.comorphism.symm := by
  rw [← Groupoid.inv_eq_inv]
  rfl

end FrobeniusTorsor

end TauCeti
