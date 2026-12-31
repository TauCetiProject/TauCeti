/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.BaseChange
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
import TauCeti.LinearAlgebra.RootSystem.EquivComp

/-!
# Extension of the base field for root models

Let `T` be a split maximal torus of a smooth affine group `G` over a field `k`, with a root model
for a based root datum `(P, b)`, and let `K` be an extension field of `k` such that `G_K` is
connected. This file shows that `T_K` has the same Weyl group as `T`, as a group of automorphisms of
the character lattice, and that the root model of `T` is also one of `T_K`.

The Weyl group of `T` is contained in that of `T_K`. Both are the Weyl group of `P`, since the
roots of `T` and `T_K` are the same, and the reflections come from rational points of the normalizer
of `T`.

## Main declarations

* `TauCeti.SplitMaximalTorus.RootModel.weylGroup_baseChange`: the Weyl group of the torus does not
  change under an extension of the base field.
* `TauCeti.SplitMaximalTorus.RootModel.baseChange`: the root model over the extension field.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
-/

public section

open TauCeti

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} {b : P.Base}
  {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {r : ℕ} {T : SplitMaximalTorus k H r} {B : HopfIdeal k H} (M : T.RootModel B b)
  (K : Type u) [Field K] [Algebra k K] [Algebra.Smooth k H]
  [ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.baseChange (K := K) H))]

include M in
/-- **The Weyl group of a split maximal torus with a root model does not change under an extension
of the base field**, for a smooth group which is connected over the larger field. -/
theorem weylGroup_baseChange :
    BialgHom.weylGroup (X := Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
        (T.baseChange K).coordinateMap.hom (T.baseChange K).surjective =
      BialgHom.weylGroup (X := Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
        T.coordinateMap.hom T.surjective := by
  have hle : BialgHom.weylGroup (X := Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
        T.coordinateMap.hom T.surjective ≤
      BialgHom.weylGroup (X := Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
        (T.baseChange K).coordinateMap.hom (T.baseChange K).surjective := fun w hw ↦
    BialgHom.conj_mem_weylGroup_of_baseChange (M := Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
      T.surjective (T.baseChange K).surjective (.refl _) (fun x ↦
        (T.baseChange_coordinateMap_hom_one_tmul K x).trans
          (DFunLike.congr_fun MonoidAlgebra.domCongr_refl _).symm) hw
  refine le_antisymm ?_ hle
  -- The root datum of the model, on the character lattice of the torus.
  let Q := P.mapDual (.refl ι) M.characterEquiv
  have hrefl (i : ι) : MulDistribMulAction.toMulAut Q.Aut
      (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) (RootPairing.Equiv.reflection Q i) ∈
        BialgHom.weylGroup T.coordinateMap.hom T.surjective := by
    obtain ⟨g, hg⟩ := M.exists_normalizerCharacterHom_apply_eq_reflection i
    refine (BialgHom.mem_weylGroup_iff_exists_normalizerCharacterHom_eq _ T.surjective).mpr
      ⟨g, MulEquiv.ext fun χ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := (M.characterEquiv.toEquiv.trans Multiplicative.ofAdd).surjective χ
    refine (hg x).trans (congrArg Multiplicative.ofAdd ?_)
    refine Eq.trans ?_ (RootPairing.Equiv.reflection_smul Q i (M.characterEquiv x)).symm
    simp [Q, RootPairing.reflection_apply]
  have hroots : Derivation.nontrivialAdjointWeights T.coordinateMap.hom =
      Set.range fun i ↦ Multiplicative.ofAdd (Q.root i) := by
    simp only [← M.range_root_eq, Q, RootPairing.mapDual_root_apply, Equiv.refl_symm,
      Equiv.refl_apply]
  rw [BialgHom.weylGroup_eq_map_weylGroup (M := ULift.{u} (Fin r) →₀ ℤ) (P := Q)
    (b.map (P.equivMapDual (.refl ι) M.characterEquiv))
    ((T.nontrivialAdjointWeights_baseChange K).trans hroots) fun i ↦ hle (hrefl i)]
  exact BialgHom.map_weylGroup_le_weylGroup hrefl

/-- **A root model over an extension field.** The torus `T_K` has the same characters, roots, simple
roots and Weyl group as `T`. -/
noncomputable def baseChange :
    (T.baseChange K).RootModel (CommHopfAlgCat.baseChangeHopfIdeal (K := K) B) b where
  characterEquiv := M.characterEquiv
  range_root_eq := M.range_root_eq.trans (T.nontrivialAdjointWeights_baseChange K).symm
  isSimpleRoot_root_iff i :=
    (T.isSimpleRoot_baseChange_iff K B _).trans (M.isSimpleRoot_root_iff i)
  weylGroupEquiv := (MulEquiv.subgroupCongr (M.weylGroup_baseChange K)).trans M.weylGroupEquiv
  weylGroupEquiv_apply _ x := M.weylGroupEquiv_apply _ x

/-- The root model over an extension field identifies the character lattices in the same way. -/
@[simp]
theorem baseChange_characterEquiv : (M.baseChange K).characterEquiv = M.characterEquiv := (rfl)

/-- The root model over an extension field identifies the Weyl groups in the same way. -/
@[simp]
theorem baseChange_weylGroupEquiv : (M.baseChange K).weylGroupEquiv =
    (MulEquiv.subgroupCongr (M.weylGroup_baseChange K)).trans M.weylGroupEquiv := (rfl)

end TauCeti.SplitMaximalTorus.RootModel
